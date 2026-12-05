"""scripts/beta-feedback offline: the token, the reading of App Store Connect, and the sealed file.

App Store Connect is a server on this machine that answers as the API does (the app, screenshot and crash
feedback across pages, crash logs, the photos) and writes down what it was asked and with which headers.
The key is a P-256 key openssl makes for the test.
"""
import base64
import contextlib
import datetime
import hashlib
import hmac
import http.server
import importlib.machinery
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import threading
import unittest
import urllib.parse

SCRIPTS = Path(__file__).resolve().parents[1]
loader = importlib.machinery.SourceFileLoader('beta_feedback', str(SCRIPTS / 'beta-feedback'))
spec = importlib.util.spec_from_loader('beta_feedback', loader)
feedback = importlib.util.module_from_spec(spec)
loader.exec_module(feedback)

NOW = datetime.datetime(2026, 12, 5, 12, 0, 0, tzinfo=datetime.timezone.utc)
PNG = b'\x89PNG\r\n\x1a\n' + b'a lock page' * 20
JPEG = b'\xff\xd8\xff\xe0' + b'a send sheet' * 20
PASSPHRASE = 'a passphrase for the test, long enough'
COMMENT = 'The lock stays on Looking through the chain'
EMAIL = 'tester@example.org'
CRASH_COMMENT = 'Crashed opening lightning invoice'
CRASH_EMAIL = 'crasher@example.org'
CRASH_LOG_TEXT = 'Incident Identifier: TEST-CRASH-1\nProcess: Winnow [123]\nException Type: EXC_CRASH\n'
CRASH_LOG_JSON = json.dumps({'app_name': 'Winnow', 'bug_type': '309', 'termination': {'code': 6}})


def unb64url(text):
    return base64.urlsafe_b64decode(text + '=' * (-len(text) % 4))


def raw_to_der(raw):
    def integer(b):
        b = b.lstrip(b'\0') or b'\0'
        b = (b'\0' + b) if b[0] & 0x80 else b
        return b'\x02' + bytes([len(b)]) + b
    body = integer(raw[:32]) + integer(raw[32:])
    return b'\x30' + bytes([len(body)]) + body


class Store(http.server.BaseHTTPRequestHandler):
    """App Store Connect, and the host its photos are on."""

    def log_message(self, *args):
        pass

    def answer(self, status, body, content_type='application/json', headers=()):
        self.send_response(status)
        self.send_header('Content-Type', content_type)
        self.send_header('Content-Length', str(len(body)))
        for name, value in headers:
            self.send_header(name, value)
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        server = self.server
        url = urllib.parse.urlsplit(self.path)
        query = urllib.parse.parse_qs(url.query)
        server.asked.append((url.path, query, self.headers.get('Authorization')))
        here = f'http://127.0.0.1:{server.server_port}'
        if url.path.startswith('/photo/'):
            if url.path == '/photo/1.png':
                return self.answer(200, PNG, 'application/octet-stream')
            if url.path == '/photo/2.jpg':
                return self.answer(200, JPEG, 'image/jpeg')
            if url.path == '/photo/moved':
                return self.answer(302, b'', headers=[('Location', f'{here}/photo/2.jpg')])
            if url.path == '/photo/away':
                return self.answer(302, b'', headers=[('Location', 'http://example.org/elsewhere.jpg')])
            return self.answer(404, b'gone', 'text/plain')
        if server.refuse:
            status = server.refuse.pop(0)
            return self.answer(status, json.dumps({'errors': [{'title': 'A refusal of the test\'s'}]}).encode())
        if url.path == '/v1/apps':
            return self.answer(200, json.dumps({'data': [
                {'type': 'apps', 'id': 'A1', 'attributes': {'bundleId': 'com.btcswift.app.other'}},
                {'type': 'apps', 'id': 'A2', 'attributes': {'bundleId': 'com.btcswift.app'}}]}).encode())
        if url.path == '/v1/apps/A2/betaFeedbackScreenshotSubmissions':
            def row(n, created, build, shots, comment=COMMENT):
                return {'type': 'betaFeedbackScreenshotSubmissions', 'id': f'S{n}', 'attributes': {
                    'createdDate': created, 'comment': comment, 'email': EMAIL, 'deviceModel': 'iPhone17,1',
                    'osVersion': '27.2', 'locale': 'en-US', 'timeZone': 'America/Los_Angeles', 'appPlatform': 'IOS',
                    'screenWidthInPoints': 402, 'screenHeightInPoints': 874,
                    'screenshots': [{'url': f'{here}{s}', 'width': 1206, 'height': 2622} for s in shots]},
                    'relationships': {'build': {'data': {'type': 'builds', 'id': f'B{build}'}}}}
            included = [{'type': 'builds', 'id': 'B42', 'attributes': {'version': '42'}},
                        {'type': 'builds', 'id': 'B41', 'attributes': {'version': '41'}}]
            cursor = query.get('cursor', ['1'])[0]
            if cursor == '1':
                rows = [row(1, '2026-12-04T18:10:23.512-08:00', 42, ['/photo/1.png', '/photo/moved']),
                        row(2, '2026-12-03T09:00:00Z', 41, ['/photo/2.jpg', '/photo/gone', '/photo/away'])]
                following = server.next_link or f'{here}/v1/apps/A2/betaFeedbackScreenshotSubmissions?cursor=2'
            elif cursor == '2':
                rows = [row(3, '2026-11-30T00:00:00+00:00', 42, [], comment=None),
                        row(4, '2026-10-01T00:00:00Z', 42, ['/photo/1.png'])]
                following = f'{here}/v1/apps/A2/betaFeedbackScreenshotSubmissions?cursor=3'
            else:
                rows, following = [], None
            return self.answer(200, json.dumps({'data': rows, 'included': included,
                                                'links': {'next': following} if following else {}}).encode())
        if url.path == '/v1/apps/A2/betaFeedbackCrashSubmissions':
            if server.crash_redirect:
                return self.answer(302, b'', headers=[('Location', server.crash_redirect)])
            if server.crash_mode == 'empty':
                return self.answer(200, json.dumps({'data': [], 'included': [], 'links': {}}).encode())

            def crash_row(n, created, build, comment=CRASH_COMMENT):
                rel = {'build': {'data': {'type': 'builds', 'id': f'B{build}'}}}
                if server.crash_related_link is not None:
                    rel['crashLog'] = {'links': {'related': server.crash_related_link}}
                elif not server.crash_omit_related:
                    rel['crashLog'] = {'links': {'related': f'{here}/v1/betaFeedbackCrashSubmissions/C{n}/crashLog'}}
                return {'type': 'betaFeedbackCrashSubmissions', 'id': f'C{n}', 'attributes': {
                    'createdDate': created, 'comment': comment, 'email': CRASH_EMAIL,
                    'deviceModel': 'iPhone17,2', 'osVersion': '27.2', 'locale': 'en-US',
                    'timeZone': 'America/Los_Angeles', 'appPlatform': 'IOS', 'devicePlatform': 'IOS',
                    'deviceFamily': 'IPHONE', 'architecture': 'arm64e', 'connectionType': 'WIFI',
                    'pairedAppleWatch': 'Watch7,5', 'appUptimeInMilliseconds': 12345,
                    'diskBytesAvailable': 10_000_000, 'diskBytesTotal': 64_000_000, 'batteryPercentage': 81,
                    'screenWidthInPoints': 440, 'screenHeightInPoints': 956, 'buildBundleId': 'com.btcswift.app'},
                    'relationships': rel}

            included = [{'type': 'builds', 'id': 'B42', 'attributes': {'version': '42'}},
                        {'type': 'builds', 'id': 'B41', 'attributes': {'version': '41'}}]
            cursor = query.get('cursor', ['1'])[0]
            if cursor == '1':
                rows = [crash_row(1, '2026-12-05T08:00:00Z', 42),
                        crash_row(2, '2026-12-02T14:30:00Z', 41, comment=None)]
                following = server.crash_next_link or f'{here}/v1/apps/A2/betaFeedbackCrashSubmissions?cursor=2'
            elif cursor == '2':
                rows = [crash_row(3, '2026-11-30T01:00:00Z', 42, comment='Crash without log'),
                        crash_row(4, '2026-10-01T00:00:00Z', 42)]
                following = f'{here}/v1/apps/A2/betaFeedbackCrashSubmissions?cursor=3'
            else:
                rows, following = [], None
            return self.answer(200, json.dumps({'data': rows, 'included': included,
                                                'links': {'next': following} if following else {}}).encode())
        if url.path.startswith('/v1/betaFeedbackCrashSubmissions/') and url.path.endswith('/crashLog'):
            cid = url.path.split('/')[3]
            override = server.crash_log_overrides.get(cid)
            if override == 'redirect':
                return self.answer(302, b'', headers=[('Location', f'{here}/v1/betaFeedbackCrashSubmissions/C1/crashLog')])
            if override == 'bad_json':
                return self.answer(200, b'not json at all', 'application/json')
            if override == 'empty':
                return self.answer(200, json.dumps({'data': {'type': 'betaCrashLogs', 'id': f'L{cid}',
                                                             'attributes': {'logText': '   '}}}).encode())
            if isinstance(override, int):
                return self.answer(override, json.dumps({'errors': [{'title': 'Crash log refusal'}]}).encode())
            if cid == 'C1':
                return self.answer(200, json.dumps({'data': {'type': 'betaCrashLogs', 'id': 'L1',
                                                             'attributes': {'logText': CRASH_LOG_TEXT}}}).encode())
            if cid == 'C2':
                return self.answer(200, json.dumps({'data': {'type': 'betaCrashLogs', 'id': 'L2',
                                                             'attributes': {'logText': CRASH_LOG_JSON}}}).encode())
            return self.answer(404, json.dumps({'errors': [{'title': 'Not found'}]}).encode())
        return self.answer(404, b'{}')


class BetaFeedback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.key = Path(cls.tmp.name) / 'AuthKey_TEST.p8'
        made = subprocess.run(['openssl', 'ecparam', '-name', 'prime256v1', '-genkey', '-noout'], capture_output=True,
                              check=True).stdout
        subprocess.run(['openssl', 'pkcs8', '-topk8', '-nocrypt', '-out', str(cls.key)], input=made, check=True)
        cls.public = Path(cls.tmp.name) / 'public.pem'
        subprocess.run(['openssl', 'pkey', '-in', str(cls.key), '-pubout', '-out', str(cls.public)], check=True)
        cls.server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Store)
        cls.server.asked, cls.server.refuse, cls.server.next_link = [], [], None
        cls.server.crash_mode, cls.server.crash_next_link = 'default', None
        cls.server.crash_related_link, cls.server.crash_omit_related = None, False
        cls.server.crash_redirect, cls.server.crash_log_overrides = None, {}
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()
        cls.tmp.cleanup()

    def setUp(self):
        self.server.asked.clear()
        self.server.refuse.clear()
        self.server.next_link = None
        self.server.crash_mode = 'default'
        self.server.crash_next_link = None
        self.server.crash_related_link = None
        self.server.crash_omit_related = False
        self.server.crash_redirect = None
        self.server.crash_log_overrides = {}
        self.work = tempfile.TemporaryDirectory()
        self.addCleanup(self.work.cleanup)
        self.out = Path(self.work.name) / 'out'

    def connect(self):
        c = feedback.Connect('KEYID', 'ISSUER', self.key, f'http://127.0.0.1:{self.server.server_port}/v1')
        c.pause = 0
        return c

    # ---- the token

    def test_the_token_is_an_es256_jwt_the_key_signed(self):
        token = feedback.mint(self.key, 'KEYID', 'ISSUER', now=1_800_000_000)
        header, payload, signature = token.split('.')
        self.assertEqual(json.loads(unb64url(header)), {'alg': 'ES256', 'kid': 'KEYID', 'typ': 'JWT'})
        self.assertEqual(json.loads(unb64url(payload)), {'iss': 'ISSUER', 'iat': 1_800_000_000,
                                                         'exp': 1_800_000_000 + 1200, 'aud': 'appstoreconnect-v1'})
        raw = unb64url(signature)
        self.assertEqual(len(raw), 64)
        der = Path(self.work.name) / 'signature.der'
        der.write_bytes(raw_to_der(raw))
        checked = subprocess.run(['openssl', 'dgst', '-sha256', '-verify', str(self.public), '-signature', str(der)],
                                 input=f'{header}.{payload}'.encode(), capture_output=True)
        self.assertEqual(checked.returncode, 0, checked.stderr)

    def test_a_der_signature_is_two_numbers_of_32_bytes(self):
        r, s = b'\x80' + b'\x01' * 31, b'\x02' * 30
        der = raw_to_der(r + s.rjust(32, b'\0'))
        self.assertEqual(feedback.der_to_raw(der), r + s.rjust(32, b'\0'))
        for broken in (b'', b'\x31\x00', der[:-3], b'\x30\x06\x02\x01\x01\x03\x01\x01'):
            with self.assertRaises(feedback.Refused):
                feedback.der_to_raw(broken)

    def test_a_key_that_is_not_one_is_refused_in_words(self):
        bad = Path(self.work.name) / 'bad.p8'
        bad.write_text('not a key')
        with self.assertRaises(feedback.Refused):
            feedback.mint(bad, 'KEYID', 'ISSUER')

    # ---- reading

    def test_the_feedback_of_the_window_is_written_with_its_photos_and_crashes(self):
        found = feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        self.assertEqual(found, {
            'submissions': 3, 'photos': 3, 'missing': 2,
            'crashes': 3, 'crash_logs': 2, 'missing_crash_logs': 1,
            'newest': '2026-12-05', 'oldest': '2026-11-30'})
        summary = json.loads((self.out / 'feedback.json').read_text())
        first, second, third = summary['submissions']
        # 18:10 in California is the next day in UTC
        self.assertEqual(first['created'], '2026-12-05T02:10:23Z')
        self.assertEqual((first['build'], first['device'], first['system'], first['screen']), ('42', 'iPhone17,1', '27.2', [402, 874]))
        self.assertEqual(first['photos'], ['01_2026-12-05_0210/1.png', '01_2026-12-05_0210/2.jpg'])
        self.assertEqual((self.out / first['photos'][0]).read_bytes(), PNG)
        # a photo that moved is followed to where photos may be; one that is gone, or moved elsewhere, is counted
        self.assertEqual((self.out / first['photos'][1]).read_bytes(), JPEG)
        self.assertEqual((second['build'], second['photos'], second['missing']), ('41', ['02_2026-12-03_0900/1.jpg'], 2))
        self.assertEqual((third['comment'], third['photos']), (None, []))

        c1, c2, c3 = summary['crashes']
        self.assertEqual((c1['created'], c1['build'], c1['device'], c1['architecture']),
                         ('2026-12-05T08:00:00Z', '42', 'iPhone17,2', 'arm64e'))
        self.assertEqual((c1['appUptimeInMilliseconds'], c1['batteryPercentage'], c1['pairedAppleWatch']),
                         (12345, 81, 'Watch7,5'))
        self.assertEqual(c1['crashLog'], 'crashes/01_2026-12-05_0800/crash.crash')
        self.assertEqual((self.out / c1['crashLog']).read_text(), CRASH_LOG_TEXT)
        self.assertEqual((c2['build'], c2['comment'], c2['crashLog']),
                         ('41', None, 'crashes/02_2026-12-02_1430/crash.json'))
        self.assertEqual((self.out / c2['crashLog']).read_text(), CRASH_LOG_JSON)
        self.assertIsNone(c3['crashLog'])

        page = (self.out / 'index.md').read_text()
        self.assertIn('> ' + COMMENT, page)
        self.assertIn('![](01_2026-12-05_0210/1.png)', page)
        self.assertIn('(2 photos could not be fetched.)', page)
        self.assertIn('## Crash feedback', page)
        self.assertIn('> ' + CRASH_COMMENT, page)
        self.assertIn('[crash log](crashes/01_2026-12-05_0800/crash.crash)', page)
        self.assertIn('[crash log](crashes/02_2026-12-02_1430/crash.json)', page)
        self.assertIn('(Crash log could not be fetched.)', page)

    def test_zero_crash_submissions_does_not_affect_screenshots(self):
        self.server.crash_mode = 'empty'
        found = feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        self.assertEqual(found, {
            'submissions': 3, 'photos': 3, 'missing': 2,
            'crashes': 0, 'crash_logs': 0, 'missing_crash_logs': 0,
            'newest': '2026-12-05', 'oldest': '2026-11-30'})
        summary = json.loads((self.out / 'feedback.json').read_text())
        self.assertEqual(summary['crashes'], [])
        self.assertEqual(len(summary['submissions']), 3)
        self.assertIn('0 crash submissions', (self.out / 'index.md').read_text())

    def test_missing_and_unfetchable_crash_logs_do_not_fail_fetch(self):
        self.server.crash_log_overrides = {'C1': 500, 'C2': 'empty', 'C3': 'bad_json'}
        found = feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        self.assertEqual((found['submissions'], found['photos']), (3, 3))
        self.assertEqual((found['crashes'], found['crash_logs'], found['missing_crash_logs']), (3, 0, 3))
        summary = json.loads((self.out / 'feedback.json').read_text())
        self.assertTrue(all(c['crashLog'] is None for c in summary['crashes']))

    def test_crash_log_fallback_path_when_relationship_link_omitted(self):
        self.server.crash_omit_related = True
        found = feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        self.assertEqual((found['crashes'], found['crash_logs']), (3, 2))
        log_queries = [a[1] for a in self.server.asked if a[0].endswith('/crashLog')]
        self.assertEqual(len(log_queries), 3)
        self.assertEqual(log_queries[0]['fields[betaCrashLogs]'], ['logText'])

    def test_the_token_goes_to_the_api_and_to_nothing_else(self):
        feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        api = [a for a in self.server.asked if a[0].startswith('/v1/')]
        photos = [a for a in self.server.asked if a[0].startswith('/photo/')]
        self.assertTrue(api and photos)
        paths = {a[0] for a in api}
        self.assertIn('/v1/apps/A2/betaFeedbackCrashSubmissions', paths)
        self.assertIn('/v1/betaFeedbackCrashSubmissions/C1/crashLog', paths)
        self.assertTrue(all(a[2] and a[2].startswith('Bearer ') and a[2].count('.') == 2 for a in api))
        self.assertTrue(all(a[2] is None for a in photos))

    def test_reading_stops_at_the_first_submission_before_the_window(self):
        feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        cursors = [a[1].get('cursor', ['1'])[0] for a in self.server.asked if a[0].endswith('ScreenshotSubmissions')]
        self.assertEqual(cursors, ['1', '2'])
        crash_cursors = [a[1].get('cursor', ['1'])[0] for a in self.server.asked if a[0].endswith('CrashSubmissions')]
        self.assertEqual(crash_cursors, ['1', '2'])

    def test_no_e_mail_address_is_asked_for_or_written_unless_testers_are(self):
        feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        asked = next(a[1] for a in self.server.asked if a[0].endswith('ScreenshotSubmissions'))
        self.assertNotIn('email', asked['fields[betaFeedbackScreenshotSubmissions]'][0].split(','))
        self.assertEqual(asked['sort'], ['-createdDate'])
        crash_asked = next(a[1] for a in self.server.asked if a[0].endswith('CrashSubmissions'))
        self.assertNotIn('email', crash_asked['fields[betaFeedbackCrashSubmissions]'][0].split(','))
        self.assertEqual(crash_asked['sort'], ['-createdDate'])
        written = (self.out / 'feedback.json').read_text() + (self.out / 'index.md').read_text()
        self.assertNotIn(EMAIL, written)
        self.assertNotIn(CRASH_EMAIL, written)
        self.server.asked.clear()
        named = Path(self.work.name) / 'named'
        feedback.fetch(self.connect(), named, days=14, testers=True, now=NOW)
        asked = next(a[1] for a in self.server.asked if a[0].endswith('ScreenshotSubmissions'))
        self.assertIn('email', asked['fields[betaFeedbackScreenshotSubmissions]'][0].split(','))
        crash_asked = next(a[1] for a in self.server.asked if a[0].endswith('CrashSubmissions'))
        self.assertIn('email', crash_asked['fields[betaFeedbackCrashSubmissions]'][0].split(','))
        summary = json.loads((named / 'feedback.json').read_text())
        self.assertEqual(summary['submissions'][0]['email'], EMAIL)
        self.assertEqual(summary['crashes'][0]['email'], CRASH_EMAIL)
        self.assertIn(CRASH_EMAIL, (named / 'index.md').read_text())

    def test_one_build_and_a_limit(self):
        found = feedback.fetch(self.connect(), self.out, days=14, build=41, now=NOW)
        self.assertEqual((found['submissions'], found['photos'], found['crashes'], found['crash_logs']), (1, 1, 1, 1))
        limited = Path(self.work.name) / 'limited'
        limited_found = feedback.fetch(self.connect(), limited, days=14, limit=1, now=NOW)
        self.assertEqual((limited_found['submissions'], limited_found['crashes']), (1, 1))

    def test_a_narrower_window(self):
        found = feedback.fetch(self.connect(), self.out, days=1, now=NOW)
        self.assertEqual((found['submissions'], found['crashes']), (1, 1))

    def test_a_next_page_on_another_host_is_not_asked(self):
        self.server.next_link = 'https://example.org/v1/apps/A2/betaFeedbackScreenshotSubmissions?cursor=2'
        with self.assertRaises(feedback.Refused) as refused:
            feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        self.assertIn('another host', str(refused.exception))

    def test_a_crash_next_page_or_relationship_link_on_another_host_is_refused(self):
        self.server.crash_next_link = 'https://example.org/v1/apps/A2/betaFeedbackCrashSubmissions?cursor=2'
        with self.assertRaises(feedback.Refused) as refused:
            feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        self.assertIn('another host', str(refused.exception))

        self.server.crash_next_link = None
        for i, bad_link in enumerate(('https://example.org/v1/betaFeedbackCrashSubmissions/C1/crashLog', '//example.org/evil')):
            self.server.asked.clear()
            self.server.crash_related_link = bad_link
            with self.assertRaises(feedback.Refused) as refused:
                feedback.fetch(self.connect(), Path(self.work.name) / f'cross_rel_{i}', days=14, now=NOW)
            self.assertIn('another host', str(refused.exception))
            self.assertFalse(any(a[0].endswith('/crashLog') for a in self.server.asked))

    def test_api_redirects_are_refused(self):
        self.server.crash_redirect = f'http://127.0.0.1:{self.server.server_port}/v1/apps'
        with self.assertRaises(feedback.Refused) as refused:
            feedback.fetch(self.connect(), self.out, days=14, now=NOW)
        self.assertIn('302', str(refused.exception))

        self.server.crash_redirect = None
        self.server.crash_log_overrides = {'C1': 'redirect'}
        with self.assertRaises(feedback.Refused) as refused:
            feedback.fetch(self.connect(), Path(self.work.name) / 'log_redir', days=14, now=NOW)
        self.assertIn('302', str(refused.exception))

    def test_crash_log_auth_refusal_propagates(self):
        for status, words in ((401, 'refused the key'), (403, 'may not read')):
            self.server.crash_log_overrides = {'C1': status}
            with self.assertRaises(feedback.Refused) as refused:
                feedback.fetch(self.connect(), Path(self.work.name) / f'crash_auth_{status}', days=14, now=NOW)
            self.assertIn(words, str(refused.exception))

    def test_a_refusal_that_may_pass_is_tried_again_and_one_that_will_not_is_said(self):
        self.server.refuse[:] = [500, 429]
        self.assertEqual(feedback.fetch(self.connect(), self.out, days=14, now=NOW)['submissions'], 3)
        for status, words in ((401, 'refused the key'), (403, 'may not read'), (400, 'A refusal of the test')):
            self.server.refuse[:] = [status]
            with self.assertRaises(feedback.Refused) as refused:
                feedback.fetch(self.connect(), Path(self.work.name) / f'refused{status}', days=14, now=NOW)
            self.assertIn(words, str(refused.exception))

    def test_an_app_the_key_cannot_see(self):
        with self.assertRaises(feedback.Refused):
            feedback.fetch(self.connect(), self.out, bundle_id='com.example.none', days=14, now=NOW)

    def test_nothing_a_tester_sent_is_printed(self):
        printed, errors = io.StringIO(), io.StringIO()
        env = {'ASC_KEY_ID': 'KEYID', 'ASC_ISSUER_ID': 'ISSUER', 'ASC_KEY_PATH': str(self.key),
               'ASC_API': f'http://127.0.0.1:{self.server.server_port}/v1'}
        old = dict(feedback.os.environ)
        feedback.os.environ.update(env)
        try:
            with contextlib.redirect_stdout(printed), contextlib.redirect_stderr(errors):
                # (every day back to the oldest of the test's)
                code = feedback.main(['fetch', '--out', str(self.out), '--days', '365', '--testers'])
        finally:
            feedback.os.environ.clear()
            feedback.os.environ.update(old)
        self.assertEqual(code, 0, errors.getvalue())
        said = printed.getvalue() + errors.getvalue()
        self.assertRegex(said, r'beta-feedback: \d+ submissions with \d+ photos.*, \d+ crashes with \d+ crash logs?')
        for private in (COMMENT, EMAIL, CRASH_COMMENT, CRASH_EMAIL, 'TEST-CRASH-1', 'EXC_CRASH',
                        'iPhone17,1', 'iPhone17,2', 'Bearer', 'KEYID'):
            self.assertNotIn(private, said)

    def test_where_a_photo_may_be_fetched_from(self):
        api, test_api = 'https://api.appstoreconnect.apple.com/v1', 'http://127.0.0.1:8000/v1'
        self.assertTrue(feedback.photo_url_allowed('https://tf-feedback.example-cdn.apple.com/a.jpg?sig=1', api))
        self.assertFalse(feedback.photo_url_allowed('http://tf-feedback.example-cdn.apple.com/a.jpg', api))
        self.assertFalse(feedback.photo_url_allowed('http://127.0.0.1:9/a.jpg', api))
        self.assertFalse(feedback.photo_url_allowed('file:///etc/passwd', api))
        self.assertTrue(feedback.photo_url_allowed('http://127.0.0.1:9/a.jpg', test_api))
        self.assertFalse(feedback.photo_url_allowed('http://example.org/a.jpg', test_api))

    def test_times_as_app_store_connect_writes_them(self):
        utc = datetime.timezone.utc
        self.assertEqual(feedback.parse_date('2026-12-04T18:10:23.512-08:00'), datetime.datetime(2026, 12, 5, 2, 10, 23, tzinfo=utc))
        self.assertEqual(feedback.parse_date('2026-12-04T18:10:23Z'), datetime.datetime(2026, 12, 4, 18, 10, 23, tzinfo=utc))
        self.assertEqual(feedback.parse_date('2026-12-04T18:10:23+0530'), datetime.datetime(2026, 12, 4, 12, 40, 23, tzinfo=utc))
        for not_a_time in (None, '', 'yesterday', '2026-13-40T00:00:00Z', '2026-12-04'):
            self.assertIsNone(feedback.parse_date(not_a_time))

    # ---- the sealed file

    def filled(self):
        plain = Path(self.work.name) / 'plain'
        feedback.fetch(self.connect(), plain, days=14, now=NOW)
        return plain

    def test_a_sealed_file_opens_to_the_same_files(self):
        plain = self.filled()
        sealed = feedback.seal(plain, PASSPHRASE)
        self.assertTrue(sealed.startswith(feedback.MAGIC))
        for private in (COMMENT.encode(), CRASH_COMMENT.encode(), CRASH_LOG_TEXT.encode(),
                        CRASH_LOG_JSON.encode(), PNG, JPEG, b'feedback.json'):
            self.assertNotIn(private, sealed)
        opened = Path(self.work.name) / 'opened'
        count = feedback.open_sealed(sealed, PASSPHRASE, opened)
        names = sorted(p.relative_to(plain).as_posix() for p in plain.rglob('*') if p.is_file())
        self.assertIn('crashes/01_2026-12-05_0800/crash.crash', names)
        self.assertIn('crashes/02_2026-12-02_1430/crash.json', names)
        self.assertEqual(count, len(names))
        self.assertEqual(sorted(p.relative_to(opened).as_posix() for p in opened.rglob('*') if p.is_file()), names)
        for name in names:
            self.assertEqual((opened / name).read_bytes(), (plain / name).read_bytes())

    def test_a_sealed_file_changed_or_under_another_passphrase_opens_to_nothing(self):
        sealed = feedback.seal(self.filled(), PASSPHRASE)
        opened = Path(self.work.name) / 'opened'
        middle = len(sealed) // 2
        for changed, passphrase in ((sealed, PASSPHRASE + '!'), (sealed[:middle] + bytes([sealed[middle] ^ 1]) + sealed[middle + 1:], PASSPHRASE),
                                    (sealed[:-1], PASSPHRASE), (b'something else', PASSPHRASE), (sealed[len(feedback.MAGIC):], PASSPHRASE)):
            with self.assertRaises(feedback.Refused):
                feedback.open_sealed(changed, passphrase, opened)
            self.assertFalse(opened.exists())

    def test_seal_and_open_from_the_command_line(self):
        plain, sealed, opened = self.filled(), Path(self.work.name) / 'feedback.sealed', Path(self.work.name) / 'opened'
        old = dict(feedback.os.environ)
        try:
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as errors:
                feedback.os.environ.pop(feedback.PASSPHRASE_ENV, None)
                self.assertEqual(feedback.main(['seal', str(plain), str(sealed)]), 1)
                self.assertIn('is not set', errors.getvalue())
                self.assertFalse(sealed.exists())
                feedback.os.environ[feedback.PASSPHRASE_ENV] = PASSPHRASE
                self.assertEqual(feedback.main(['seal', str(plain), str(sealed)]), 0)
                self.assertEqual(feedback.main(['open', str(sealed), str(opened)]), 0)
                self.assertNotIn(PASSPHRASE, errors.getvalue())
        finally:
            feedback.os.environ.clear()
            feedback.os.environ.update(old)
        self.assertEqual((opened / 'feedback.json').read_bytes(), (plain / 'feedback.json').read_bytes())

    def test_a_short_passphrase_seals_nothing(self):
        with self.assertRaises(feedback.Refused):
            feedback.seal(self.filled(), 'short')

    def test_a_sealed_file_is_not_opened_over_other_files(self):
        sealed = feedback.seal(self.filled(), PASSPHRASE)
        opened = Path(self.work.name) / 'opened'
        opened.mkdir()
        (opened / 'mine.txt').write_text('kept')
        with self.assertRaises(feedback.Refused):
            feedback.open_sealed(sealed, PASSPHRASE, opened)
        self.assertEqual([p.name for p in opened.iterdir()], ['mine.txt'])

    def test_only_plain_files_of_its_own_come_out_of_a_sealed_file(self):
        def sealed_with(build):
            packed = io.BytesIO()
            with tarfile.open(fileobj=packed, mode='w:gz') as tar:
                build(tar)
            salt = b'\x07' * 16
            body = feedback.MAGIC + salt + feedback.cipher(PASSPHRASE, packed.getvalue(), decrypt=False)
            return body + hmac.new(feedback.mac_key(PASSPHRASE, salt), body, hashlib.sha256).digest()

        def named(name):
            def build(tar):
                good = tarfile.TarInfo('index.md')
                good.size = 2
                tar.addfile(good, io.BytesIO(b'ok'))
                info = tarfile.TarInfo(name)
                info.size = 4
                tar.addfile(info, io.BytesIO(b'evil'))
            return build

        def link(tar):
            info = tarfile.TarInfo('link')
            info.type, info.linkname = tarfile.SYMTYPE, '/etc/passwd'
            tar.addfile(info)

        opened = Path(self.work.name) / 'opened'
        for build in (named('../outside'), named('/tmp/absolute'), named('a/../../b'), named('.hidden'), named('a//b'), link):
            with self.assertRaises(feedback.Refused):
                feedback.open_sealed(sealed_with(build), PASSPHRASE, opened)
            # and nothing of it was written, the good file before the bad one included
            self.assertFalse(opened.exists() and any(opened.iterdir()))
        self.assertFalse((Path(self.work.name) / 'outside').exists())


if __name__ == '__main__':
    unittest.main()
