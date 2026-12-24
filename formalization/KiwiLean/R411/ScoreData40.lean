import KiwiLean.R411.ScoreRows

/-! Endpoint test certificates for 40 ≤ n ≤ 54.
The two scalars are the lower square-root brackets at the respective
test points. Entries for the correction factor are indexed by k−1. -/
namespace KiwiLean.R411.HighTable

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

private def row40 : List ℕ := [
  626,625,626,628,631,634,639,645,651,660,669,679,692,705,720,
  738,757,778,802,829,859,893,930,973,1022,1078,1142,0,0,0,
  0,0,0,0,0,0]
theorem done40 : Done 40 := done_of (by decide) 50312 48180 row40 (by decide +kernel)

private def row41 : List ℕ := [
  618,618,619,620,623,626,630,636,642,650,658,668,679,692,706,
  722,740,759,781,806,833,864,898,937,980,1030,1086,1151,0,0,
  0,0,0,0,0,0,0]
theorem done41 : Done 41 := done_of (by decide) 50941 48836 row41 (by decide +kernel)

private def row42 : List ℕ := [
  611,611,611,613,615,618,622,627,633,640,648,657,668,680,693,
  707,724,742,762,785,810,838,869,904,943,987,1037,1094,1159,0,
  0,0,0,0,0,0,0,0]
theorem done42 : Done 42 := done_of (by decide) 51562 49484 row42 (by decide +kernel)

private def row43 : List ℕ := [
  604,603,604,605,607,610,614,619,625,631,639,647,657,668,680,
  694,709,726,744,765,788,814,842,874,909,949,994,1044,1102,1168,
  0,0,0,0,0,0,0,0,0]
theorem done43 : Done 43 := done_of (by decide) 52176 50123 row43 (by decide +kernel)

private def row44 : List ℕ := [
  597,597,597,598,600,603,607,611,616,622,630,638,647,657,668,
  681,695,711,728,747,768,792,818,847,879,915,955,1001,1052,1110,
  0,0,0,0,0,0,0,0,0,0]
theorem done44 : Done 44 := done_of (by decide) 52782 50754 row44 (by decide +kernel)

private def row45 : List ℕ := [
  590,590,590,592,593,596,599,603,608,614,621,628,637,646,657,
  669,682,697,713,730,750,772,796,822,851,884,921,961,1007,1059,
  1118,0,0,0,0,0,0,0,0,0,0]
theorem done45 : Done 45 := done_of (by decide) 53382 51377 row45 (by decide +kernel)

private def row46 : List ℕ := [
  584,584,584,585,587,589,592,596,601,606,613,620,628,637,647,
  658,670,683,698,715,733,753,775,799,826,856,889,926,968,1014,
  1067,1126,0,0,0,0,0,0,0,0,0,0]
theorem done46 : Done 46 := done_of (by decide) 53975 51993 row46 (by decide +kernel)

private def row47 : List ℕ := [
  578,577,578,579,580,583,586,589,594,599,605,611,619,627,637,
  647,658,671,685,700,717,736,756,779,803,831,861,895,932,974,
  1021,1074,0,0,0,0,0,0,0,0,0,0,0]
theorem done47 : Done 47 := done_of (by decide) 54561 52602 row47 (by decide +kernel)

private def row48 : List ℕ := [
  572,571,572,573,574,576,579,583,587,591,597,603,610,618,627,
  637,648,659,672,687,702,720,739,759,782,807,835,866,900,938,
  980,1028,1081,0,0,0,0,0,0,0,0,0,0,0]
theorem done48 : Done 48 := done_of (by decide) 55142 53204 row48 (by decide +kernel)

private def row49 : List ℕ := [
  566,566,566,567,568,570,573,576,580,584,590,596,602,610,618,
  627,637,648,661,674,689,705,722,742,763,786,811,840,871,905,
  943,986,1034,1088,0,0,0,0,0,0,0,0,0,0,0]
theorem done49 : Done 49 := done_of (by decide) 55716 53798 row49 (by decide +kernel)

private def row50 : List ℕ := [
  560,560,560,561,562,564,567,570,573,578,583,588,595,602,609,
  618,627,638,649,662,676,691,707,725,745,766,790,816,844,876,
  910,949,992,1041,0,0,0,0,0,0,0,0,0,0,0,
  0]
theorem done50 : Done 50 := done_of (by decide) 56284 54387 row50 (by decide +kernel)

private def row51 : List ℕ := [
  555,555,555,555,557,559,561,564,567,571,576,581,587,594,601,
  609,618,628,639,651,663,677,693,709,728,748,770,793,820,849,
  880,916,955,999,1048,0,0,0,0,0,0,0,0,0,0,
  0,0]
theorem done51 : Done 51 := done_of (by decide) 56847 54969 row51 (by decide +kernel)

private def row52 : List ℕ := [
  549,549,549,550,551,553,555,558,561,565,569,574,580,586,593,
  601,609,619,629,640,652,665,679,695,712,731,751,773,797,824,
  853,885,921,961,1005,1054,0,0,0,0,0,0,0,0,0,
  0,0,0]
theorem done52 : Done 52 := done_of (by decide) 57404 55545 row52 (by decide +kernel)

private def row53 : List ℕ := [
  544,544,544,545,546,548,550,552,555,559,563,568,573,579,586,
  593,601,610,619,630,641,653,667,681,697,715,734,754,777,801,
  828,858,890,926,966,1011,1061,0,0,0,0,0,0,0,0,
  0,0,0,0]
theorem done53 : Done 53 := done_of (by decide) 57956 56115 row53 (by decide +kernel)

private def row54 : List ℕ := [
  539,539,539,540,541,542,544,547,550,553,557,562,567,572,578,
  585,593,601,610,620,631,642,655,669,684,700,717,737,757,780,
  805,832,862,895,932,972,1017,0,0,0,0,0,0,0,0,
  0,0,0,0,0]
theorem done54 : Done 54 := done_of (by decide) 58503 56680 row54 (by decide +kernel)

#print axioms done40
#print axioms done54
end KiwiLean.R411.HighTable
