import KiwiLean.R412.RandomTableBudget
import KiwiLean.R412.ForestKit

/-!
# R412: the arithmetic hypotheses for the forest input are derived

The input grid includes the fixed normalization and all level widths.
A site's column is a literal column of the LP; all listed routes have
the fixed-host word bound. Neither the number of levels nor an upper
bound on the size of the preprocessing guesses is a hypothesis.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
    [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] (R : Scheme X J I B L E)

def tableBits := R.enc + Nat.clog 2 (1000000*R.Δ)

theorem steps_le_columns (x : X) (e : E) : R.steps e ≤ R.sheet.size := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  let f (z : E) := rulerSize (Fintype.card X) (Fintype.card (J×I×X)) (R.steps z)
  have he : R.steps e ≤ f e := by
    refine le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_right _ ?_).trans (Nat.le_add_left _ _))
    exact Nat.add_pos_left hn _
  have hh : f e ≤ ∑ z, f z := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e)
  exact (he.trans hh).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos R.N)).trans (Nat.le_add_left ..))

theorem static_bits (x : X) :
    R.tables.StaticBits R.tableBits R.sheet.size
      (StarPlan.allowance (Fintype.card E) (Fintype.card L)) := by
  obtain ⟨_,hden,hK,hs,hb⟩ := R.precision (Fintype.card_pos_iff.mpr ⟨x⟩)
  have he : R.enc ≤ R.tableBits := Nat.le_add_right ..
  have ha : R.b+1 ≤ 2^R.enc := by exact_mod_cast hb
  refine ⟨fun z => by simp [tables],hK.mono he,Short.nat ((show R.b ≤ 2^R.enc by omega).trans
    (Nat.pow_le_pow_right (by decide) he)),fun j hj => (hs j hj).mono he,
    fun _ _ => ?_,fun _ => ?_,R.steps_le_columns x,?_⟩
  · have hh : Fintype.card I ≤ 2^R.enc := hden
    change Short R.tableBits (1/(Fintype.card I:ℚ))
    rw [one_div]
    exact (Short.nat hh).inv.mono he
  · have hh : 1000000*R.Δ ≤ 2^(Nat.clog 2 (1000000*R.Δ)) := Nat.le_pow_clog (by decide) _
    change Short R.tableBits (1000000*(R.Δ:ℚ))
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Short.nat hh).mono (show _ ≤ R.tableBits from Nat.le_add_left ..)
  intro u v p hp
  exact R.plan.word_bound u v (mem_filter.mp hp).1

#print axioms static_bits
end KiwiLean.R412.Routing.Scheme
