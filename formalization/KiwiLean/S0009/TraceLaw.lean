import KiwiLean.S0009.DriftPeak
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Exact law of concatenating independent weighted words, and
its specialization to consecutive first passages. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

def appendEvent (W : Set Word) : Set (Word × Word) := {u | u.1++u.2 ∈ W}

lemma pair_meas (W : Set (Word × Word)) : MeasurableSet W :=
  (Set.to_countable W).measurableSet

lemma Coin.trace_law (P : Coin) {A B : Set Word} (h : Stop A)
    [SFinite (P.law.restrict B)] (W : Set Word) :
    ((P.law.restrict A).prod (P.law.restrict B)) (appendEvent W) =
      P.law (W ∩ join A B) := by
  let T (u : Word) := {v | u++v ∈ W} ∩ B
  have E : W ∩ join A B = chain A T := by
    ext w
    constructor
    · rintro ⟨e,u,hu,v,hv,rfl⟩
      exact ⟨u,hu,v,⟨e,hv⟩,rfl⟩
    rintro ⟨u,hu,v,⟨e,hv⟩,rfl⟩
    exact ⟨e,u,hu,v,hv,rfl⟩
  rw [Measure.prod_apply (pair_meas _),lintegral_countable _ (Set.to_countable A),E,
    P.chain_law h]
  refine tsum_congr fun w => ?_
  rw [P.atom,Measure.restrict_apply (word_meas _),mul_comm]
  rfl

namespace Tilt
variable (V : Tilt)

lemma split_at (a b : ℕ) (W : Set Word) :
    ((V.through a).prod (V.through b)) (appendEvent W) = V.through (a+b) W := by
  have : SFinite (V.drift.law.restrict (pass b)) := inferInstanceAs (SFinite (V.through b))
  rw [through,through,through,V.drift.trace_law (pass_stop _),Measure.restrict_apply (word_meas _),
    Nat.cast_add,pass_add (Or.inl ⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩)]

lemma split_at_real (a b : ℕ) (W : Set Word) :
    (V.through (a+b)).real W = ((V.through a).prod (V.through b)).real (appendEvent W) := by
  rw [measureReal_def,measureReal_def,V.split_at]

lemma scaled_pass (n : ℕ) :
    V.killed.law.restrict (pass n) = ENNReal.ofReal (V.r^n) • V.through n := by
  ext s hs
  rw [Measure.restrict_apply hs,Measure.smul_apply,smul_eq_mul,through,
    Measure.restrict_apply hs,V.law (z := n) (fun _ hw => hw.2.1),zpow_natCast]

end Tilt
end KiwiLean.S0009
