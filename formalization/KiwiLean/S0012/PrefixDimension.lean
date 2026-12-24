import KiwiLean.S0012.TreeBoundary
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-! Passing a full-dimensional positive-mass child subtree to the parent
uses the exact boundary similarity (not just an abstract dimension claim). -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

/-- Prefix a genuine infinite ray by a finite Ulam address. -/
def prependRay (v : Address) (x : BoundaryRay) : BoundaryRay where
  seq n := if h : n<v.length then v[n] else x.seq (n-v.length)

theorem prependRay_tail (v : Address) (x : BoundaryRay) (n : ℕ) :
    (prependRay v x).seq (v.length+n)=x.seq n := by simp [prependRay]

theorem prependRay_injective (v : Address) : Function.Injective (prependRay v) := by
  intro x y h
  cases x with | mk x =>
    cases y with | mk y =>
      congr 1; funext n
      have H := congrArg (fun z : BoundaryRay => z.seq (v.length+n)) h
      simpa only [prependRay_tail] using H

private theorem seq_ne_of_ne {x y : BoundaryRay} (h : x≠y) : x.seq≠y.seq := by
  intro e; exact h (by cases x; cases y; congr)

theorem prependRay_firstDiff (v : Address) {x y : BoundaryRay} (h : x≠y) :
    PiNat.firstDiff (prependRay v x).seq (prependRay v y).seq = v.length+PiNat.firstDiff x.seq y.seq := by
  let k := PiNat.firstDiff x.seq y.seq
  have hn := seq_ne_of_ne (fun he => h (prependRay_injective v he))
  have diff : (prependRay v x).seq (v.length+k) ≠ (prependRay v y).seq (v.length+k) := by
    rw [prependRay_tail,prependRay_tail]
    exact PiNat.apply_firstDiff_ne (seq_ne_of_ne h)
  have same (i : ℕ) (hi : i<v.length+k) : (prependRay v x).seq i = (prependRay v y).seq i := by
    by_cases hI : i<v.length
    · simp [prependRay,hI]
    · simp only [prependRay,hI,dite_false]
      apply PiNat.apply_eq_of_lt_firstDiff
      change i-v.length<k
      omega
  apply le_antisymm
  · by_contra hh; push Not at hh
    exact diff (PiNat.apply_eq_of_lt_firstDiff hh)
  · by_contra hh; push Not at hh
    exact PiNat.apply_firstDiff_ne hn (same _ hh)

/-- Exact e^{-length} similarity of actual ray metrics. -/
theorem prependRay_dist (v : Address) (x y : BoundaryRay) :
    dist (prependRay v x) (prependRay v y) = Real.exp (-(v.length:ℝ))*dist x y := by
  by_cases h : x=y
  · subst y; simp
  have h' : prependRay v x ≠ prependRay v y := fun he => h (prependRay_injective v he)
  change rayDist (prependRay v x) (prependRay v y) = _*rayDist x y
  simp only [rayDist,h,h',ite_false,prependRay_firstDiff v h,Nat.cast_add]
  rw [← Real.exp_add]
  ring_nf

theorem prependRay_lipschitz (v : Address) : LipschitzWith 1 (prependRay v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [prependRay_dist]
  simp only [NNReal.coe_one,one_mul]
  exact mul_le_of_le_one_left dist_nonneg (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem prependRay_antilipschitz (v : Address) :
    AntilipschitzWith ⟨Real.exp (v.length:ℝ),Real.exp_nonneg _⟩ (prependRay v) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  rw [prependRay_dist]
  change dist x y ≤ Real.exp (v.length:ℝ)*(Real.exp (-(v.length:ℝ))*dist x y)
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem prependRay_dim (v : Address) (A : Set BoundaryRay) : dimH (prependRay v '' A) = dimH A := by
  exact le_antisymm ((prependRay_lipschitz v).dimH_image_le A)
    ((prependRay_antilipschitz v).le_dimH_image A)

/-- If the parent's true consistent flow has positive mass on a descendant
cone, a lower bound for all full-mass sets of its conditional flow is also
one for all full-mass sets of the parent. -/
theorem full_mass_lower_from_descendant (μ ν : Measure BoundaryRay) (v : Address) (a : ℝ≥0∞)
    (ha : a≠0) (hcons : ∀ B : Set BoundaryRay, MeasurableSet B → μ (B∩addressCone v)=a*ν (prependRay v ⁻¹' B))
    (s : ℝ≥0∞) (hs : ∀ B : Set BoundaryRay, MeasurableSet B → ν Bᶜ=0 → s≤dimH B)
    (B : Set BoundaryRay) (hB : MeasurableSet B) (hfull : μ Bᶜ=0) : s≤dimH B := by
  have H := hcons Bᶜ hB.compl
  have zero : μ (Bᶜ∩addressCone v)=0 := le_antisymm ((measure_mono inter_subset_left).trans_eq hfull) bot_le
  rw [zero,eq_comm,mul_eq_zero] at H
  have hν : ν (prependRay v ⁻¹' B)ᶜ=0 := by
    rw [← preimage_compl]
    exact H.resolve_left ha
  have hmeas : MeasurableSet (prependRay v ⁻¹' B) := ((prependRay_lipschitz v).continuous.measurable hB)
  exact (hs _ hmeas hν).trans ((prependRay_antilipschitz v).dimH_preimage_le B)

#print axioms prependRay_dist
#print axioms prependRay_dim
#print axioms full_mass_lower_from_descendant
end
end KiwiLean.S0012
