import KiwiLean.S0047.BaseGeo9Part016
import KiwiLean.S0047.BaseGeo9Part017
/-! Generated from staircase-8-9-cert.json by emit-signed-replay.py. Kernel checks only. -/
namespace KiwiLean.S0047.BaseCert
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 35000
def bb9_2323 : Cover := .fork 0 15 bb9_2324 bb9_2329
theorem cbb9_2323 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 10 0) bb9_2323=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2324,cbb9_2329⟩
def bb9_2339 : Cover := .fork 5 3 bb9_2340 bb9_2341
theorem cbb9_2339 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 10 1) 4 5) 9 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 0 14) bb9_2339=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2340,cbb9_2341⟩
def bb9_2335 : Cover := .fork 9 1 bb9_2336 bb9_2339
theorem cbb9_2335 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 10 1) 4 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 0 14) bb9_2335=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2336,cbb9_2339⟩
def bb9_2333 : Cover := .fork 4 4 bb9_2334 bb9_2335
theorem cbb9_2333 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) 0 14) bb9_2333=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2334,cbb9_2335⟩
def bb9_2332 : Cover := .fork 0 14 bb9_2333 bb9_2346
theorem cbb9_2332 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 10 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) bb9_2332=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2333,cbb9_2346⟩
def bb9_2322 : Cover := .fork 10 0 bb9_2323 bb9_2332
theorem cbb9_2322 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) 0 18) bb9_2322=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2323,cbb9_2332⟩
def bb9_2357 : Cover := .fork 8 1 bb9_2358 bb9_2363
theorem cbb9_2357 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 0 19) 0 22) 0 24) 9 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) bb9_2357=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2358,cbb9_2363⟩
def bb9_2353 : Cover := .fork 9 0 bb9_2354 bb9_2357
theorem cbb9_2353 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 0 19) 0 22) 0 24) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) bb9_2353=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2354,cbb9_2357⟩
def bb9_2351 : Cover := .fork 0 23 bb9_2352 bb9_2353
theorem cbb9_2351 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 0 19) 0 22) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) bb9_2351=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2352,cbb9_2353⟩
def bb9_2347 : Cover := .fork 0 21 bb9_2348 bb9_2351
theorem cbb9_2347 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 0 19) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) bb9_2347=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2348,cbb9_2351⟩
def bb9_2321 : Cover := .fork 0 18 bb9_2322 bb9_2347
theorem cbb9_2321 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 11 0) bb9_2321=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2322,cbb9_2347⟩
def bb9_2367 : Cover := .fork 11 1 bb9_2368 bb9_2373
theorem cbb9_2367 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 0 11) 0 9) bb9_2367=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2368,cbb9_2373⟩
def bb9_2378 : Cover := .fork 0 10 bb9_2379 bb9_2382
theorem cbb9_2378 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 10) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 0 11) bb9_2378=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2379,cbb9_2382⟩
def bb9_2374 : Cover := .fork 2 5 bb9_2375 bb9_2378
theorem cbb9_2374 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 0 11) bb9_2374=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2375,cbb9_2378⟩
def bb9_2366 : Cover := .fork 0 9 bb9_2367 bb9_2374
theorem cbb9_2366 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 0 11) bb9_2366=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2367,cbb9_2374⟩
def bb9_2388 : Cover := .fork 3 4 bb9_2389 bb9_2394
theorem cbb9_2388 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 5 2) bb9_2388=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2389,cbb9_2394⟩
def bb9_2404 : Cover := .fork 2 4 bb9_2405 bb9_2406
theorem cbb9_2404 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) 5 3) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) 1 5) bb9_2404=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2405,cbb9_2406⟩
def bb9_2403 : Cover := .fork 1 5 bb9_2404 bb9_2411
theorem cbb9_2403 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) 5 3) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) bb9_2403=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2404,cbb9_2411⟩
def bb9_2399 : Cover := .fork 12 0 bb9_2400 bb9_2403
theorem cbb9_2399 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) 5 3) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) bb9_2399=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2400,cbb9_2403⟩
def bb9_2387 : Cover := .fork 5 2 bb9_2388 bb9_2399
theorem cbb9_2387 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 12) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) bb9_2387=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2388,cbb9_2399⟩
def bb9_2365 : Cover := .fork 0 11 bb9_2366 bb9_2387
theorem cbb9_2365 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 11 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 14) bb9_2365=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2366,cbb9_2387⟩
def bb9_2422 : Cover := .fork 2 4 bb9_2423 bb9_2428
theorem cbb9_2422 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 12 1) 1 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) 3 3) bb9_2422=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2423,cbb9_2428⟩
def bb9_2418 : Cover := .fork 1 5 bb9_2419 bb9_2422
theorem cbb9_2418 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) 3 3) bb9_2418=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2419,cbb9_2422⟩
def bb9_2429 : Cover := .fork 0 15 bb9_2430 bb9_2435
theorem cbb9_2429 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 12 1) 3 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) bb9_2429=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2430,cbb9_2435⟩
def bb9_2417 : Cover := .fork 3 3 bb9_2418 bb9_2429
theorem cbb9_2417 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 12 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) bb9_2417=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2418,cbb9_2429⟩
def bb9_2415 : Cover := .fork 12 0 bb9_2416 bb9_2417
theorem cbb9_2415 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 0 17) bb9_2415=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2416,cbb9_2417⟩
def bb9_2438 : Cover := .fork 2 3 bb9_2439 bb9_2444
theorem cbb9_2438 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 1 4) 0 20) bb9_2438=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2439,cbb9_2444⟩
def bb9_2437 : Cover := .fork 0 20 bb9_2438 bb9_2445
theorem cbb9_2437 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 0 18) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) 1 4) bb9_2437=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2438,cbb9_2445⟩
def bb9_2436 : Cover := .fork 1 4 bb9_2437 bb9_2450
theorem cbb9_2436 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) 0 18) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) bb9_2436=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2437,cbb9_2450⟩
def bb9_2414 : Cover := .fork 0 17 bb9_2415 bb9_2436
theorem cbb9_2414 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 11 1) 0 15) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) bb9_2414=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2415,cbb9_2436⟩
def bb9_2364 : Cover := .fork 0 14 bb9_2365 bb9_2414
theorem cbb9_2364 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 11 1) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) bb9_2364=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2365,cbb9_2414⟩
def bb9_2320 : Cover := .fork 11 0 bb9_2321 bb9_2364
theorem cbb9_2320 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut startLo 7 2) (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 13 0) bb9_2320=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2321,cbb9_2364⟩
def bb9_2463 : Cover := .fork 3 5 bb9_2464 bb9_2467
theorem cbb9_2463 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 2 6) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 15 0) 0 9) bb9_2463=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2464,cbb9_2467⟩
def bb9_2461 : Cover := .fork 3 4 bb9_2462 bb9_2463
theorem cbb9_2461 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 2 6) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 15 0) 0 9) bb9_2461=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2462,cbb9_2463⟩
def bb9_2459 : Cover := .fork 2 5 bb9_2460 bb9_2461
theorem cbb9_2459 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 15 0) 0 9) bb9_2459=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2460,cbb9_2461⟩
def bb9_2458 : Cover := .fork 0 9 bb9_2459 bb9_2470
theorem cbb9_2458 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 15 0) bb9_2458=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2459,cbb9_2470⟩
def bb9_2475 : Cover := .fork 5 2 bb9_2476 bb9_2477
theorem cbb9_2475 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 13 1) 0 9) bb9_2475=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2476,cbb9_2477⟩
def bb9_2482 : Cover := .fork 0 10 bb9_2483 bb9_2486
theorem cbb9_2482 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 15 1) 0 10) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 13 1) bb9_2482=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2483,cbb9_2486⟩
def bb9_2474 : Cover := .fork 0 9 bb9_2475 bb9_2482
theorem cbb9_2474 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) 13 1) bb9_2474=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2475,cbb9_2482⟩
def bb9_2473 : Cover := .fork 13 1 bb9_2474 bb9_2491
theorem cbb9_2473 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 15 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) bb9_2473=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2474,cbb9_2491⟩
def bb9_2457 : Cover := .fork 15 0 bb9_2458 bb9_2473
theorem cbb9_2457 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut startLo 7 2) 13 1) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 4 3) bb9_2457=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2458,cbb9_2473⟩
def bb9_2496 : Cover := .fork 1 5 bb9_2497 bb9_2502
theorem cbb9_2496 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 5 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 10 1) 2 5) bb9_2496=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2497,cbb9_2502⟩
def bb9_2494 : Cover := .fork 5 3 bb9_2495 bb9_2496
theorem cbb9_2494 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 10 1) 2 5) bb9_2494=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2495,cbb9_2496⟩
def bb9_2493 : Cover := .fork 2 5 bb9_2494 bb9_2503
theorem cbb9_2493 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 10 1) bb9_2493=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2494,cbb9_2503⟩
def bb9_2511 : Cover := .fork 14 0 bb9_2512 bb9_2517
theorem cbb9_2511 : checkTree 9 (fun _=>true) (fun _=>true) (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut (lowerCut startLo 7 2) 13 1) 4 4) 10 2) 1 6) 3 5) (upperCut (upperCut (upperCut (upperCut (upperCut (fun _=>tri 9) 1 6) 6 2) 16 0) 0 11) 2 5) bb9_2511=true := Bool.and_eq_true_iff.mpr ⟨cbb9_2512,cbb9_2517⟩

end
end KiwiLean.S0047.BaseCert
