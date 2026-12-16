import KiwiLean.R412.ClockDensity
import KiwiLean.R412.DyadicCharge

/-!
# R412: the observable weights of the perturbation argument

The entire diameter band is aggregated at each label vertex,
not merely those labels later assigned to one tested bin. Both
the required local density and the pointwise upper bound follow
for these actual weights, with no supplied ball estimates.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Threshold Tuples

variable {X I : Type*} (A : Family I X) (z : I → X) (D : PseudoMetricSpace X)

def band (r : ℝ) :=
  A.labels.filter fun i => size D (A.points i) ∈ Set.Ico r (2*r)

def observed (r : ℝ) (x : X) :=
  ∑ i ∈ band A D r with z i = x, A.mass i

theorem observed_nn (r : ℝ) (x : X) : 0 ≤ observed A z D r x :=
  sum_nonneg fun _ hi => A.nonnegative _ (mem_filter.mp (mem_filter.mp hi).1).1

theorem observed_sum (r : ℝ) (U : Finset X) :
    ∑ x ∈ U, observed A z D r x = ∑ i ∈ band A D r with z i ∈ U, A.mass i := by
  let S := (band A D r).filter (fun i => z i ∈ U)
  have he : ∀ i ∈ S, z i ∈ U := fun _ hi => (mem_filter.mp hi).2
  rw [← sum_fiberwise_of_maps_to he A.mass]
  refine sum_congr rfl fun x hx => sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [S,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ hx⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem observed_estimate [Fintype X] (r t B : ℝ) (x : X)
    (hb : ∀ U : Finset I, U ⊆ A.labels → (∀ i ∈ U, pdist D x (z i) ≤ t) →
      (∀ i ∈ U, size D (A.points i) ∈ Set.Ico r (2*r)) → ∑ i ∈ U, A.mass i ≤ B) :
    ∑ y with pdist D y x ≤ t, observed A z D r y ≤ B := by
  rw [observed_sum]
  refine hb _ (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1)
    (fun i hi => ?_) (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)
  rw [pdist_sym]
  exact (mem_filter.mp (mem_filter.mp hi).2).2

namespace Charts

variable {A z D} {E : Type*} [Fintype E] [Fintype X] [DecidableEq X] {M N m : ℕ}
  {Q : Charts X E} {C : Clock X I M N m} {W : History X M} {r : ℝ}

theorem Coherent.ball_bound (L : Q.Coherent C W D) (V : Q.Valid C) (H : C.Input)
    (HW : C.Complete W) (h0 : ∀ a b, pdist (W.previous 0) a b = 0)
    (hp : C.Passing W) (hv : C.Volume z) (hr : 1 ≤ r) :
    BallBound (observed C.labels z D r) (pdist D) r (Q.densityCost C*C.K) := by
  intro x t ht
  rw [mul_comm t,← le_div_iff₀' (zero_lt_one.trans_le hr)]
  exact observed_estimate _ _ _ _ _ _ _
    fun _ hu hz hd => L.density V H HW h0 hp hv hr ht hu hz hd

omit [DecidableEq X] in
theorem observed_le {B : ℝ} (hr : 1 ≤ r)
    (hb : BallBound (observed A z D r) (pdist D) r B) (x : X) :
    observed A z D r x ≤ B := by
  have he := (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hr)).mp (hb x r le_rfl)
  exact (single_le_sum (f := observed A z D r) (fun _ _ => observed_nn _ _ _ _ _)
    (mem_filter.mpr ⟨mem_univ _,(pdist_zero _ _).le.trans (zero_le_one.trans hr)⟩)).trans he

end Charts

end KiwiLean.R412.Bump
