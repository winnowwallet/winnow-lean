/-! # FIPS 203 ML-KEM-768 parameters and precomputed NTT tables (`PqcCt.MlKemParams`)

Exact FIPS 203 constants for ML-KEM-768 (`k = 3`, `η₁ = 2`, `η₂ = 2`, `d_u = 10`, `d_v = 4`),
plus signed Montgomery (`QINV = -3327`, `q · QINV ≡ 1 mod 2^16`) and Barrett (`V = 20159`)
constants and bit-reversed `ζ = 17` twiddle factors (`zetasStd`, `zetasMont`). -/

namespace PqcCt.MlKem768

def n : Nat := 256
def q : Nat := 3329
def qI16 : Int16 := 3329
def qI32 : Int32 := 3329
def qU32 : UInt32 := 3329
def qU64 : UInt64 := 3329

def k : Nat := 3
def eta1 : Nat := 2
def eta2 : Nat := 2
def du : Nat := 10
def dv : Nat := 4

def ekSize : Nat := 384 * k + 32          -- 1184 bytes
def dkPkeSize : Nat := 384 * k            -- 1152 bytes
def dkSize : Nat := 768 * k + 96          -- 2400 bytes
def ctSize : Nat := 32 * (du * k + dv)    -- 1088 bytes
def ssSize : Nat := 32                    -- 32 bytes
def seedSize : Nat := 64                  -- 64 bytes (d || z)

/-- Signed 16-bit inverse of `q = 3329` modulo `2^16`: `3329 * (-3327) ≡ 1 (mod 65536)`. -/
def qInvI16 : Int16 := -3327
def qInvI32 : Int32 := -3327

/-- Barrett multiplier `round(2^26 / 3329) = 20159`. -/
def barrettV : Int32 := 20159

/-- InvNTT scaling factor `128⁻¹ · (2^16)² mod 3329 = 1441` (centered Montgomery form). -/
def invNttF : Int16 := 1441

/-- Division-free `compress_d` multiplier `⌈2^32 / 3329⌉ = 1290168`.
Exact for all `x ∈ [0, 3328]` and `d ∈ {1, 4, 5, 10, 11}`. -/
def compressMul : UInt64 := 1290168

/-- Standard-form twiddle factors `17^(BitRev7(i)) mod 3329` for `i ∈ [0, 128)`. -/
def zetasStd : Array UInt16 := #[
     1, 1729, 2580, 3289, 2642,  630, 1897,  848,
  1062, 1919,  193,  797, 2786, 3260,  569, 1746,
   296, 2447, 1339, 1476, 3046,   56, 2240, 1333,
  1426, 2094,  535, 2882, 2393, 2879, 1974,  821,
   289,  331, 3253, 1756, 1197, 2304, 2277, 2055,
   650, 1977, 2513,  632, 2865,   33, 1320, 1915,
  2319, 1435,  807,  452, 1438, 2868, 1534, 2402,
  2647, 2617, 1481,  648, 2474, 3110, 1227,  910,
    17, 2761,  583, 2649, 1637,  723, 2288, 1100,
  1409, 2662, 3281,  233,  756, 2156, 3015, 3050,
  1703, 1651, 2789, 1789, 1847,  952, 1461, 2687,
   939, 2308, 2437, 2388,  733, 2337,  268,  641,
  1584, 2298, 2037, 3220,  375, 2549, 2090, 1645,
  1063,  319, 2773,  757, 2099,  561, 2466, 2594,
  2804, 1092,  403, 1026, 1143, 2150, 2775,  886,
  1722, 1212, 1874, 1029, 2110, 2935,  885, 2154
]

/-- Signed Montgomery-form twiddle factors `17^(BitRev7(i)) · 2^16 mod 3329` centered in `(-q/2, q/2)`. -/
def zetasMont : Array Int16 := #[
  -1044,  -758,  -359, -1517,  1493,  1422,   287,   202,
   -171,   622,  1577,   182,   962, -1202, -1474,  1468,
    573, -1325,   264,   383,  -829,  1458, -1602,  -130,
   -681,  1017,   732,   608, -1542,   411,  -205, -1571,
   1223,   652,  -552,  1015, -1293,  1491,  -282, -1544,
    516,    -8,  -320,  -666, -1618, -1162,   126,  1469,
   -853,   -90,  -271,   830,   107, -1421,  -247,  -951,
   -398,   961, -1508,  -725,   448, -1065,   677, -1275,
  -1103,   430,   555,   843, -1251,   871,  1550,   105,
    422,   587,   177,  -235,  -291,  -460,  1574,  1653,
   -246,   778,  1159,  -147,  -777,  1483,  -602,  1119,
  -1590,   644,  -872,   349,   418,   329,  -156,   -75,
    817,  1097,   603,   610,  1322, -1285, -1465,   384,
  -1215,  -136,  1218, -1335,  -874,   220, -1187, -1659,
  -1185, -1530, -1278,   794, -1510,  -854,  -870,   478,
   -108,  -308,   996,   991,   958, -1460,  1522,  1628
]

/-- Access `zetasMont[i]` cleanly with total bounds fallback. -/
@[inline] def zetaMont (i : Nat) : Int16 :=
  if h : i < zetasMont.size then zetasMont[i]'h else 0

/-- Access `zetasStd[i]` cleanly with total bounds fallback. -/
@[inline] def zetaStd (i : Nat) : UInt16 :=
  if h : i < zetasStd.size then zetasStd[i]'h else 0

end PqcCt.MlKem768
