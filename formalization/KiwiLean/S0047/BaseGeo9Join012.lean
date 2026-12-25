import KiwiLean.S0047.BaseGeo9Join002
import KiwiLean.S0047.BaseGeo9Join008
import KiwiLean.S0047.BaseGeo9Join009
import KiwiLean.S0047.BaseGeo9Join011
import KiwiLean.S0047.BaseGeo9Part015
import KiwiLean.S0047.BaseGeo9Part016
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_2168 : Cover := .fork 2 7 bb9_2169 bb9_2176
theorem cbb9_2168 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) 2 7) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) bb9_2168=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2169,cbb9_2176⟩
def bb9_2152 : Cover := .fork 2 6 bb9_2153 bb9_2168
theorem cbb9_2152 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 4 3) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) bb9_2152=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2153,cbb9_2168⟩
def bb9_2144 : Cover := .fork 4 2 bb9_2145 bb9_2152
theorem cbb9_2144 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 0 11) bb9_2144=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2145,cbb9_2152⟩
def bb9_2181 : Cover := .fork 0 12 bb9_2182 bb9_2187
theorem cbb9_2181 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 3 2) 0 13) bb9_2181=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2182,cbb9_2187⟩
def bb9_2180 : Cover := .fork 0 13 bb9_2181 bb9_2192
theorem cbb9_2180 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 0 12) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) 3 2) bb9_2180=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2181,cbb9_2192⟩
def bb9_2193 : Cover := .fork 4 2 bb9_2194 bb9_2199
theorem cbb9_2193 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 0 12) 3 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) bb9_2193=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2194,cbb9_2199⟩
def bb9_2179 : Cover := .fork 3 2 bb9_2180 bb9_2193
theorem cbb9_2179 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 0 12) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) bb9_2179=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2180,cbb9_2193⟩
def bb9_2143 : Cover := .fork 0 11 bb9_2144 bb9_2179
theorem cbb9_2143 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 6 1) bb9_2143=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2144,cbb9_2179⟩
def bb9_2209 : Cover := .fork 0 9 bb9_2210 bb9_2215
theorem cbb9_2209 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) 4 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 1 8) bb9_2209=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2210,cbb9_2215⟩
def bb9_2203 : Cover := .fork 4 2 bb9_2204 bb9_2209
theorem cbb9_2203 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 1 8) bb9_2203=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2204,cbb9_2209⟩
def bb9_2217 : Cover := .fork 0 9 bb9_2218 bb9_2223
theorem cbb9_2217 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) 0 10) bb9_2217=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2218,cbb9_2223⟩
def bb9_2216 : Cover := .fork 0 10 bb9_2217 bb9_2224
theorem cbb9_2216 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) 1 9) (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) bb9_2216=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2217,cbb9_2224⟩
def bb9_2202 : Cover := .fork 1 8 bb9_2203 bb9_2216
theorem cbb9_2202 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) 15 1) (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) bb9_2202=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2203,cbb9_2216⟩
def bb9_2200 : Cover := .fork 15 0 bb9_2201 bb9_2202
theorem cbb9_2200 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) 6 2) (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) bb9_2200=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2201,cbb9_2202⟩
def bb9_2142 : Cover := .fork 6 1 bb9_2143 bb9_2200
theorem cbb9_2142 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 2 5) (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) bb9_2142=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2143,cbb9_2200⟩
def bb9_2042 : Cover := .fork 2 4 bb9_2043 bb9_2142
theorem cbb9_2042 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) (upperCut (upperCut (fun _=>tri 9) 7 1) 3 3) bb9_2042=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2043,cbb9_2142⟩
def bb9_2232 : Cover := .fork 4 3 bb9_2233 bb9_2236
theorem cbb9_2232 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 1 8) 0 9) 0 8) bb9_2232=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2233,cbb9_2236⟩
def bb9_2231 : Cover := .fork 0 8 bb9_2232 bb9_2239
theorem cbb9_2231 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 1 8) 0 9) bb9_2231=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2232,cbb9_2239⟩
def bb9_2244 : Cover := .fork 2 4 bb9_2245 bb9_2250
theorem cbb9_2244 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) 0 10) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 1 8) bb9_2244=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2245,cbb9_2250⟩
def bb9_2230 : Cover := .fork 0 9 bb9_2231 bb9_2244
theorem cbb9_2230 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) 1 8) bb9_2230=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2231,cbb9_2244⟩
def bb9_2251 : Cover := .fork 2 4 bb9_2252 bb9_2257
theorem cbb9_2251 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) bb9_2251=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2252,cbb9_2257⟩
def bb9_2229 : Cover := .fork 1 8 bb9_2230 bb9_2251
theorem cbb9_2229 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) bb9_2229=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2230,cbb9_2251⟩
def bb9_2227 : Cover := .fork 15 0 bb9_2228 bb9_2229
theorem cbb9_2227 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 3 4) bb9_2227=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2228,cbb9_2229⟩
def bb9_2262 : Cover := .fork 2 6 bb9_2263 bb9_2268
theorem cbb9_2262 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 3 5) 15 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 0 9) 0 8) bb9_2262=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2263,cbb9_2268⟩
def bb9_2261 : Cover := .fork 0 8 bb9_2262 bb9_2269
theorem cbb9_2261 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 3 5) 15 1) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 0 9) bb9_2261=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2262,cbb9_2269⟩
def bb9_2259 : Cover := .fork 15 0 bb9_2260 bb9_2261
theorem cbb9_2259 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 3 5) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) 0 9) bb9_2259=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2260,cbb9_2261⟩
def bb9_2258 : Cover := .fork 0 9 bb9_2259 bb9_2270
theorem cbb9_2258 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 3 5) (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) bb9_2258=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2259,cbb9_2270⟩
def bb9_2226 : Cover := .fork 3 4 bb9_2227 bb9_2258
theorem cbb9_2226 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) (upperCut (upperCut (fun _=>tri 9) 7 1) 6 1) bb9_2226=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2227,cbb9_2258⟩
def bb9_2280 : Cover := .fork 0 12 bb9_2281 bb9_2286
theorem cbb9_2280 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 0 11) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 8) bb9_2280=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2281,cbb9_2286⟩
def bb9_2276 : Cover := .fork 0 10 bb9_2277 bb9_2280
theorem cbb9_2276 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 8) bb9_2276=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2277,cbb9_2280⟩
def bb9_2289 : Cover := .fork 0 9 bb9_2290 bb9_2293
theorem cbb9_2289 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 1 9) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 9) 0 10) bb9_2289=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2290,cbb9_2293⟩
def bb9_2288 : Cover := .fork 0 10 bb9_2289 bb9_2296
theorem cbb9_2288 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 1 9) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) 1 9) bb9_2288=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2289,cbb9_2296⟩
def bb9_2287 : Cover := .fork 1 9 bb9_2288 bb9_2297
theorem cbb9_2287 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 1 9) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) bb9_2287=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2288,cbb9_2297⟩
def bb9_2275 : Cover := .fork 1 8 bb9_2276 bb9_2287
theorem cbb9_2275 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 5 2) bb9_2275=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2276,cbb9_2287⟩
def bb9_2299 : Cover := .fork 6 2 bb9_2300 bb9_2303
theorem cbb9_2299 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 5 3) (upperCut (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) 0 9) bb9_2299=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2300,cbb9_2303⟩
def bb9_2298 : Cover := .fork 0 9 bb9_2299 bb9_2306
theorem cbb9_2298 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 5 3) (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) bb9_2298=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2299,cbb9_2306⟩
def bb9_2274 : Cover := .fork 5 2 bb9_2275 bb9_2298
theorem cbb9_2274 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) (upperCut (upperCut (fun _=>tri 9) 7 1) 2 5) bb9_2274=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2275,cbb9_2298⟩
def bb9_2307 : Cover := .fork 2 6 bb9_2308 bb9_2313
theorem cbb9_2307 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) 2 6) (upperCut (fun _=>tri 9) 7 1) bb9_2307=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2308,cbb9_2313⟩
def bb9_2273 : Cover := .fork 2 5 bb9_2274 bb9_2307
theorem cbb9_2273 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) 6 2) (upperCut (fun _=>tri 9) 7 1) bb9_2273=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2274,cbb9_2307⟩
def bb9_2225 : Cover := .fork 6 1 bb9_2226 bb9_2273
theorem cbb9_2225 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) 3 4) (upperCut (fun _=>tri 9) 7 1) bb9_2225=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2226,cbb9_2273⟩
def bb9_2041 : Cover := .fork 3 3 bb9_2042 bb9_2225
theorem cbb9_2041 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) 5 2) (upperCut (fun _=>tri 9) 7 1) bb9_2041=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2042,cbb9_2225⟩
def bb9_1643 : Cover := .fork 5 1 bb9_1644 bb9_2041
theorem cbb9_1643 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 10 1) 1 8) 13 1) (upperCut (fun _=>tri 9) 7 1) bb9_1643=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1644,cbb9_2041⟩
def bb9_1563 : Cover := .fork 13 0 bb9_1564 bb9_1643
theorem cbb9_1563 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 10 1) 1 8) (upperCut (fun _=>tri 9) 7 1) bb9_1563=true := Bool.and_eq_true_iff.mpr ⟨cbb9_1564,cbb9_1643⟩
def bb9_0423 : Cover := .fork 1 7 bb9_0424 bb9_1563
theorem cbb9_0423 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 10 1) (upperCut (fun _=>tri 9) 7 1) bb9_0423=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0424,cbb9_1563⟩
def bb9_0001 : Cover := .fork 10 0 bb9_0002 bb9_0423
theorem cbb9_0001 : checkTree 9 (fun _=>true) (fun _=>true) startLo (upperCut (fun _=>tri 9) 7 1) bb9_0001=true := Bool.and_eq_true_iff.mpr ⟨cbb9_0002,cbb9_0423⟩

end
end KiwiLean.S0047.BaseCert
