// pqsb-gpu-host: runs the compute kernel that Lean/PqsbGpu.lean writes, and nothing else.
//
// A test harness for a Mac, not part of the wallet. It knows nothing of SHA-256 or of a lock: it compiles the
// Metal source it is given, binds two buffers of numbers (the job's words and the table), and for a run of
// locktimes hands back the ones whose bit the kernel set, in order.
//
//     pqsb-gpu-host KERNEL.metal
//
// then, a line each on standard input:
//     params FILE          the job's words, 32-bit little-endian
//     table FILE           the table's bytes
//     run START COUNT      COUNT a multiple of 32; answers a 32-bit count and that many 32-bit locktimes
//     quit

import Foundation
import Metal

func fail(_ text: String) -> Never {
    FileHandle.standardError.write((text + "\n").data(using: .utf8)!)
    exit(1)
}

guard CommandLine.arguments.count == 2 else { fail("usage: pqsb-gpu-host KERNEL.metal") }
guard let device = MTLCreateSystemDefaultDevice() else { fail("no Metal device") }
guard let source = try? String(contentsOfFile: CommandLine.arguments[1], encoding: .utf8) else { fail("cannot read the kernel") }
let library: MTLLibrary
do { library = try device.makeLibrary(source: source, options: nil) } catch { fail("kernel does not compile: \(error)") }
guard let function = library.makeFunction(name: "scan") else { fail("no function scan") }
let pipeline: MTLComputePipelineState
do { pipeline = try device.makeComputePipelineState(function: function) } catch { fail("no pipeline: \(error)") }
guard let queue = device.makeCommandQueue() else { fail("no queue") }

let most = 1 << 21  // threads a dispatch, 32 locktimes each
guard let out = device.makeBuffer(length: most * 4, options: .storageModeShared) else { fail("no buffer") }
var params: MTLBuffer? = nil
var table: MTLBuffer? = nil

func load(_ path: String) -> MTLBuffer {
    guard let data = FileManager.default.contents(atPath: path), !data.isEmpty else { fail("cannot read \(path)") }
    return data.withUnsafeBytes { device.makeBuffer(bytes: $0.baseAddress!, length: data.count, options: .storageModeShared)! }
}

FileHandle.standardError.write("pqsb-gpu-host: \(device.name)\n".data(using: .utf8)!)

while let line = readLine() {
    let words = line.split(separator: " ").map(String.init)
    guard let verb = words.first else { continue }
    switch verb {
    case "params": params = load(words[1])
    case "table": table = load(words[1])
    case "run":
        guard let params, let table, var start = UInt32(words[1]), var left = Int(words[2]), left % 32 == 0 else { fail("bad run") }
        var hits: [UInt32] = []
        while left > 0 {
            let threads = min(most, left / 32)
            guard let buffer = queue.makeCommandBuffer(), let encoder = buffer.makeComputeCommandEncoder() else { fail("no encoder") }
            encoder.setComputePipelineState(pipeline)
            encoder.setBuffer(params, offset: 0, index: 0)
            encoder.setBuffer(table, offset: 0, index: 1)
            encoder.setBuffer(out, offset: 0, index: 2)
            var first = start
            encoder.setBytes(&first, length: 4, index: 3)
            encoder.dispatchThreads(MTLSize(width: threads, height: 1, depth: 1),
                threadsPerThreadgroup: MTLSize(width: pipeline.maxTotalThreadsPerThreadgroup, height: 1, depth: 1))
            encoder.endEncoding()
            buffer.commit()
            buffer.waitUntilCompleted()
            if let error = buffer.error { fail("run failed: \(error)") }
            let masks = out.contents().bindMemory(to: UInt32.self, capacity: threads)
            for i in 0..<threads where masks[i] != 0 {
                var mask = masks[i]
                while mask != 0 {
                    hits.append(start &+ UInt32(i * 32 + mask.trailingZeroBitCount))
                    mask &= mask - 1
                }
            }
            start = start &+ UInt32(truncatingIfNeeded: threads * 32)
            left -= threads * 32
        }
        var answer = Data()
        var count = UInt32(hits.count).littleEndian
        withUnsafeBytes(of: &count) { answer.append(contentsOf: $0) }
        hits.withUnsafeBytes { answer.append(contentsOf: $0) }
        FileHandle.standardOutput.write(answer)
    case "quit": exit(0)
    default: fail("unknown: \(line)")
    }
}
