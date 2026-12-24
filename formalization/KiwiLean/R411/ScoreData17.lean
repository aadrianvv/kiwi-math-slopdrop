import KiwiLean.R411.ScoreRows

/-! Endpoint test certificates for 17 ≤ n ≤ 39.
The two scalars are the lower square-root brackets at the respective
test points. Entries for the correction factor are indexed by k−1. -/
namespace KiwiLean.R411.HighTable

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

private def row17 : List ℕ := [
  953,957,969,990,1021,1063,1119,1192,1286,1410,1575,0,0]
theorem done17 : Done 17 := done_of (by decide) 32667 29277 row17 (by decide +kernel)

private def row18 : List ℕ := [
  927,930,940,958,984,1020,1067,1127,1204,1303,1432,1602,0,0]
theorem done18 : Done 18 := done_of (by decide) 33628 30345 row18 (by decide +kernel)

private def row19 : List ℕ := [
  903,905,914,929,952,982,1022,1073,1137,1218,1321,1454,1630,0,0]
theorem done19 : Done 19 := done_of (by decide) 34561 31376 row19 (by decide +kernel)

private def row20 : List ℕ := [
  880,883,890,903,923,949,983,1026,1080,1148,1232,1339,1477,0,0,
  0]
theorem done20 : Done 20 := done_of (by decide) 35470 32375 row20 (by decide +kernel)

private def row21 : List ℕ := [
  860,861,868,879,896,919,948,986,1032,1089,1159,1247,1358,1499,0,
  0,0]
theorem done21 : Done 21 := done_of (by decide) 36356 33344 row21 (by decide +kernel)

private def row22 : List ℕ := [
  840,842,847,857,872,892,918,950,990,1039,1098,1172,1262,1376,1521,
  0,0,0]
theorem done22 : Done 22 := done_of (by decide) 37222 34285 row22 (by decide +kernel)

private def row23 : List ℕ := [
  822,823,828,837,850,868,890,918,953,995,1046,1109,1184,1278,1395,
  1543,0,0,0]
theorem done23 : Done 23 := done_of (by decide) 38067 35201 row23 (by decide +kernel)

private def row24 : List ℕ := [
  805,806,810,818,830,845,865,890,920,957,1002,1055,1119,1198,1294,
  1413,0,0,0,0]
theorem done24 : Done 24 := done_of (by decide) 38894 36094 row24 (by decide +kernel)

private def row25 : List ℕ := [
  789,790,794,801,811,825,843,865,891,924,962,1009,1064,1130,1211,
  1309,1431,0,0,0,0]
theorem done25 : Done 25 := done_of (by decide) 39704 36965 row25 (by decide +kernel)

private def row26 : List ℕ := [
  774,774,778,784,793,806,822,841,865,894,928,968,1016,1073,1142,
  1224,1325,1449,0,0,0,0]
theorem done26 : Done 26 := done_of (by decide) 40498 37817 row26 (by decide +kernel)

private def row27 : List ℕ := [
  760,760,763,769,777,788,802,820,841,867,897,933,975,1024,1083,
  1153,1238,1340,0,0,0,0,0]
theorem done27 : Done 27 := done_of (by decide) 41277 38649 row27 (by decide +kernel)

private def row28 : List ℕ := [
  746,747,749,754,762,772,785,800,820,842,869,901,938,982,1033,
  1093,1165,1251,1356,0,0,0,0,0]
theorem done28 : Done 28 := done_of (by decide) 42041 39464 row28 (by decide +kernel)

private def row29 : List ℕ := [
  733,734,736,740,747,756,768,782,800,820,844,873,906,944,989,
  1041,1103,1177,1265,1371,0,0,0,0,0]
theorem done29 : Done 29 := done_of (by decide) 42791 40263 row29 (by decide +kernel)

private def row30 : List ℕ := [
  721,721,723,728,734,742,753,766,781,800,822,847,876,911,950,
  996,1050,1113,1188,1278,0,0,0,0,0,0]
theorem done30 : Done 30 := done_of (by decide) 43528 41046 row30 (by decide +kernel)

private def row31 : List ℕ := [
  710,710,712,715,721,728,738,750,764,781,801,824,850,881,916,
  957,1004,1059,1124,1200,1291,0,0,0,0,0,0]
theorem done31 : Done 31 := done_of (by decide) 44254 41814 row31 (by decide +kernel)

private def row32 : List ℕ := [
  699,699,700,704,709,716,725,735,748,764,782,802,826,854,885,
  922,964,1012,1068,1134,1212,1304,0,0,0,0,0,0]
theorem done32 : Done 32 := done_of (by decide) 44967 42568 row32 (by decide +kernel)

private def row33 : List ℕ := [
  688,688,690,693,697,704,712,722,734,748,764,783,804,829,858,
  890,928,971,1020,1077,1144,1223,1317,0,0,0,0,0,0]
theorem done33 : Done 33 := done_of (by decide) 45670 43310 row33 (by decide +kernel)

private def row34 : List ℕ := [
  678,678,679,682,686,692,700,709,720,733,747,765,784,807,833,
  862,896,934,978,1028,1087,1155,1235,0,0,0,0,0,0,0]
theorem done34 : Done 34 := done_of (by decide) 46361 44038 row34 (by decide +kernel)

private def row35 : List ℕ := [
  668,668,669,672,676,681,688,697,707,718,732,748,766,787,810,
  837,867,901,940,985,1036,1096,1165,1246,0,0,0,0,0,0,
  0]
theorem done35 : Done 35 := done_of (by decide) 47043 44755 row35 (by decide +kernel)

private def row36 : List ℕ := [
  659,659,660,662,666,671,677,685,694,705,718,732,749,768,789,
  813,841,872,907,947,992,1045,1105,1175,1258,0,0,0,0,0,
  0,0]
theorem done36 : Done 36 := done_of (by decide) 47715 45461 row36 (by decide +kernel)

private def row37 : List ℕ := [
  650,650,651,653,657,661,667,674,683,693,704,718,733,750,770,
  792,817,845,877,912,953,1000,1053,1114,1185,0,0,0,0,0,
  0,0,0]
theorem done37 : Done 37 := done_of (by decide) 48377 46156 row37 (by decide +kernel)

private def row38 : List ℕ := [
  642,642,642,644,648,652,657,664,672,681,692,704,718,734,752,
  772,795,821,849,882,918,960,1007,1061,1123,1196,0,0,0,0,
  0,0,0,0]
theorem done38 : Done 38 := done_of (by decide) 49031 46840 row38 (by decide +kernel)

private def row39 : List ℕ := [
  634,633,634,636,639,643,648,654,661,670,680,691,704,719,736,
  754,775,798,825,854,887,924,967,1015,1069,1132,1206,0,0,0,
  0,0,0,0,0]
theorem done39 : Done 39 := done_of (by decide) 49676 47515 row39 (by decide +kernel)

#print axioms done17
#print axioms done39
end KiwiLean.R411.HighTable
