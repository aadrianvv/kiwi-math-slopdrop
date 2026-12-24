import KiwiLean.S0047.HookData
import KiwiLean.S0047.NodeRows
import KiwiLean.S0047.Prefix64Nodes000
import KiwiLean.S0047.Prefix64Nodes016
namespace KiwiLean.S0047
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
attribute [local irreducible] mnWithIdentity
theorem src64node_352 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,1,1] [] = 39742621049806303638145494758400000 := by
  rw [mnWithIdentity]; decide
theorem src64node_353 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,1,1,1] [] = 411302019449463940359884385423360000 := by
  rw [mnWithIdentity]; decide
theorem src64node_354 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,1,1,1,1] [] = 3430488699565651513795222423206000000 := by
  rw [mnWithIdentity]; decide
theorem src64node_355 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,1,1,1,1,1,1] [] = 152057622122574944708298614640327936000 := by
  rw [mnWithIdentity]; decide
theorem src64node_356 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,3] [] = 205566449276654366573782677007440000 := by
  rw [mnWithIdentity]; decide
theorem src64node_357 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,3,1] [] = 4548401041218010714587044212617600000 := by
  rw [mnWithIdentity]; decide
theorem src64node_358 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,3,1,1] [] = 58468437562573401967001294189669376000 := by
  rw [mnWithIdentity]; decide
theorem src64node_359 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,3,1,1,1] [] = 560528097163365038701452445816830000000 := by
  rw [mnWithIdentity]; decide
theorem src64node_360 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,3,1,1,1,1,1] [] = 29862101935557997047927529296500981232000 := by
  rw [mnWithIdentity]; decide
theorem src64node_361 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,3,2] [] = 41598255210300384705553072186958400000 := by
  rw [mnWithIdentity]; decide
theorem src64node_362 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,3,2,2] [] = 4218171125740589659492966073191833600000 := by
  rw [mnWithIdentity]; decide
theorem src64node_363 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,3,2,2,1] [] = 62680404615569693356689962420643900000000 := by
  rw [mnWithIdentity]; decide
theorem src64node_364 : mnWithIdentity hookRowDimension [13,10,8,7,6,6,4,3,2,2,1,1,1] [] = 4746707967795885543827434722162770350080000 := by
  rw [mnWithIdentity]; decide
theorem src64node_365 : mnWithIdentity hookRowDimension [9,8,8,7,6,6,4,3,2,2,1,1,1] [2] = (-156841415214414162571967041814400000) := by
  apply mnWithIdentity_node (V := [([9,7,7,7,6,6,4,3,2,2,1,1,1],39742621049806303638145494758400000),([9,8,8,7,5,5,4,3,2,2,1,1,1],151682158134992644066310231228400000),([9,8,8,7,6,4,4,3,2,2,1,1,1],146335291707228524887720445712000000),([9,8,8,7,6,6,4,3,1,1,1,1,1],36432292299299646063022708599600000),([9,8,8,7,6,6,4,3,2,2,1],75319635437544093692209052940000000)])
  · intro w hw
    have he : sparseLower [9,8,8,7,6,6,4,3,2,2,1,1,1] ([9,8,8,7,6,6,4,3,2,2,1,1,1].sum - 2) = {[9,7,7,7,6,6,4,3,2,2,1,1,1],[9,8,8,7,5,5,4,3,2,2,1,1,1],[9,8,8,7,6,4,4,3,2,2,1,1,1],[9,8,8,7,6,6,4,3,1,1,1,1,1],[9,8,8,7,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_1.trans (by decide)
    · exact src64node_2.trans (by decide)
    · exact src64node_3.trans (by decide)
    · exact src64node_4.trans (by decide)
    · exact src64node_5.trans (by decide)
  · decide
theorem src64node_366 : mnWithIdentity hookRowDimension [9,9,8,7,6,6,4,3,2,2,1,1,1] [2] = (-1215612367337825385901609356720000000) := by
  apply mnWithIdentity_node (V := [([8,8,8,7,6,6,4,3,2,2,1,1,1],205566449276654366573782677007440000),([9,9,8,7,5,5,4,3,2,2,1,1,1],1276392985704716655196689824556000000),([9,9,8,7,6,4,4,3,2,2,1,1,1],1246792035201360517552981804506000000),([9,9,8,7,6,6,4,3,1,1,1,1,1],318837758061749629787907825562560000),([9,9,8,7,6,6,4,3,2,2,1],661607209496065251896210834100000000)])
  · intro w hw
    have he : sparseLower [9,9,8,7,6,6,4,3,2,2,1,1,1] ([9,9,8,7,6,6,4,3,2,2,1,1,1].sum - 2) = {[8,8,8,7,6,6,4,3,2,2,1,1,1],[9,9,8,7,5,5,4,3,2,2,1,1,1],[9,9,8,7,6,4,4,3,2,2,1,1,1],[9,9,8,7,6,6,4,3,1,1,1,1,1],[9,9,8,7,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact src64node_0.trans (by decide)
    · exact src64node_9.trans (by decide)
    · exact src64node_10.trans (by decide)
    · exact src64node_12.trans (by decide)
    · exact src64node_14.trans (by decide)
  · decide
theorem src64node_367 : mnWithIdentity hookRowDimension [10,8,8,7,6,6,4,3,2,2,1,1,1] [2] = (-1640260083578914841856260737056768000) := by
  apply mnWithIdentity_node (V := [([8,8,8,7,6,6,4,3,2,2,1,1,1],205566449276654366573782677007440000),([10,7,7,7,6,6,4,3,2,2,1,1,1],411302019449463940359884385423360000),([10,8,8,7,5,5,4,3,2,2,1,1,1],1831410184464738902202791122429920000),([10,8,8,7,6,4,4,3,2,2,1,1,1],1776948423877157745344282465144832000),([10,8,8,7,6,6,4,3,1,1,1,1,1],449124699868174924772090623991280000),([10,8,8,7,6,6,4,3,2,2,1],930938052950349186439559747364480000)])
  · intro w hw
    have he : sparseLower [10,8,8,7,6,6,4,3,2,2,1,1,1] ([10,8,8,7,6,6,4,3,2,2,1,1,1].sum - 2) = {[8,8,8,7,6,6,4,3,2,2,1,1,1],[10,7,7,7,6,6,4,3,2,2,1,1,1],[10,8,8,7,5,5,4,3,2,2,1,1,1],[10,8,8,7,6,4,4,3,2,2,1,1,1],[10,8,8,7,6,6,4,3,1,1,1,1,1],[10,8,8,7,6,6,4,3,2,2,1]} := by decide
    rw [he] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact src64node_0.trans (by decide)
    · exact src64node_16.trans (by decide)
    · exact src64node_19.trans (by decide)
    · exact src64node_20.trans (by decide)
    · exact src64node_22.trans (by decide)
    · exact src64node_24.trans (by decide)
  · decide
end KiwiLean.S0047
