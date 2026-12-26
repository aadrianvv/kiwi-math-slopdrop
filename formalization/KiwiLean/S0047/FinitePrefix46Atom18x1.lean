import KiwiLean.S0047.FinitePrefix46Atom18x2
import KiwiLean.S0047.FinitePieceCached
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem block205328rows0sum : (block205328rows0.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (210695388026323200,138968689408348800) := by decide +kernel

private theorem block205328rows1sum : (block205328rows1.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (18812129973436800,-6864005027880000) := by decide +kernel

private theorem block205328rows2sum : (block205328rows2.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (4616759529782400,-2507191145659200) := by decide +kernel

private theorem block205328rows3sum : (block205328rows3.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (-793827530496000,7334729962560000) := by decide +kernel

private theorem block205328rows4sum : (block205328rows4.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (-2690441936582400,-23800332005049600) := by decide +kernel

private theorem block205328rows5sum : (block205328rows5.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (2643943215513600,806224837017600) := by decide +kernel

private theorem block205328rows6sum : (block205328rows6.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (-797756088729600,-12078128808345600) := by decide +kernel

private theorem block205328rows7sum : (block205328rows7.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (-2670949112832000,1963526339174400) := by decide +kernel

private theorem block205328rows8sum : (block205328rows8.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (670207329792000,-1385534268518400) := by decide +kernel

private theorem block205328rows9sum : (block205328rows9.map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (0,0) := by decide +kernel

private theorem atom55431y99sum : ((quickPartitionRows 18 18).map (cachedPair 18 block205328X [2,2,2,2,2,2,2,2,2])).sum =
    (230485453406208000,102437979291648000) := by
  rw [block205328classes]
  simp only [List.map_append,List.sum_append,
    block205328rows0sum,
    block205328rows1sum,
    block205328rows2sum,
    block205328rows3sum,
    block205328rows4sum,
    block205328rows5sum,
    block205328rows6sum,
    block205328rows7sum,
    block205328rows8sum,
    block205328rows9sum]
  decide +kernel

theorem atom55431y99 : Both (rowsShape [5,5,4,3,1]) (columnShape [9,9]) := by
  refine dual (n:=18) [5,5,4,3,1] [9,9] [2,2,2,2,2,2,2,2,2] (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  exact cached_suffices block205328valid (by decide) atom55431y99sum (by decide) (by decide)

#print axioms atom55431y99
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
