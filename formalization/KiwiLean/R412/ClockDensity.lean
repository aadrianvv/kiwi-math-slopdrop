import KiwiLean.R412.FirstCrossing

/-!
# R412: the diameter-sensitive estimate after the coherent enlargement

This uses a direct alternative to the dyadic summation in §5.
Given the final size in [R,2R), the upper bound encloses the
entire label in the 3t ball. A nonexceptional label crosses the
real threshold r = R/(2 C₀ b + radial span) in the earlier metric.
Charge at that threshold only, or use the total ball mass if r ≤ 1.
This also covers R = 1 and includes the exceptional labels.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Charts
open Clock

variable {X I E : Type*} [Fintype E] {M N m : ℕ} (Q : Charts X E)
  (C : Clock X I M N m)

def densityCost := Q.exceptionCost N + Q.loss C.b * Q.initialCost C

variable {C}

theorem density_pos (H : C.Input) : 0 < Q.densityCost C :=
  add_pos_of_nonneg_of_pos (Q.exception_nn N) (mul_pos (zero_lt_one.trans_le (Q.loss_ge H.hb))
    (Q.initial_pos H))

variable {Q} [Fintype X] [DecidableEq X] {W : History X M} {D : PseudoMetricSpace X}
  {U : Finset I} {x : X} {R t : ℝ} {z : I → X}

theorem Coherent.good_density (L : Q.Coherent C W D) (V : Q.Valid C) (H : C.Input)
    (HW : C.Complete W) (h0 : ∀ a b, pdist (W.previous 0) a b = 0)
    (hp : C.Passing W) (hv : C.Volume z) (hR : 1 ≤ R) (ht : R ≤ t)
    (hu : U ⊆ C.labels.labels) (hz : ∀ i ∈ U, pdist D x (z i) ≤ t)
    (hd : ∀ i ∈ U, size D (C.labels.points i) ∈ Set.Ico R (2*R))
    (hg : ∀ i ∈ U, ¬Q.wraps C i) :
    ∑ i ∈ U, C.labels.mass i ≤ Q.loss C.b * Q.initialCost C * C.K * t / R := by
  let S := univ.filter fun y => pdist D x y ≤ 3*t
  have hb (y : X) (hy : y ∈ S) : pdist (C.delta W N) x y ≤ 3*t :=
    (L.dominates x y).trans (mem_filter.mp hy).2
  have hs (i : I) (hi : i ∈ U) : C.labels.points i ⊆ S :=
    fun _ hy => mem_filter.mpr ⟨mem_univ _,hv.contained (hu hi) ht (hz i hi) (hd i hi).2 hy⟩
  have hl := Q.loss_ge H.hb
  have hl' := zero_lt_one.trans_le hl
  have hR' := zero_lt_one.trans_le hR
  have hr := div_pos hR' hl'
  have ht' := (div_le_self hR'.le hl).trans ht
  have he (i : I) (hi : i ∈ U) : R / Q.loss C.b ≤ size (C.delta W N) (C.labels.points i) :=
    (div_le_iff₀' hl').mpr ((hd i hi).1.trans (L.enlargement H HW V (hu hi) (hg i hi)))
  refine (L.initial_mass V H HW h0 hp hv hr ht' (hR.trans ht) hb hu hs
    (fun i hi => (L.dominates _ _).trans (hz i hi)) he).trans ?_
  exact le_of_eq (by field_simp)

theorem Coherent.density (L : Q.Coherent C W D) (V : Q.Valid C) (H : C.Input)
    (HW : C.Complete W) (h0 : ∀ a b, pdist (W.previous 0) a b = 0)
    (hp : C.Passing W) (hv : C.Volume z) (hR : 1 ≤ R) (ht : R ≤ t)
    (hu : U ⊆ C.labels.labels) (hz : ∀ i ∈ U, pdist D x (z i) ≤ t)
    (hd : ∀ i ∈ U, size D (C.labels.points i) ∈ Set.Ico R (2*R)) :
    ∑ i ∈ U, C.labels.mass i ≤ Q.densityCost C * C.K * t / R := by
  have hR' := zero_lt_one.trans_le hR
  unfold densityCost
  rw [add_mul,add_mul,add_div]
  refine alternatives (fun i _ => Classical.em (Q.wraps C i)) ?_ ?_
  · intro Y hy hh
    refine (V.exceptional_all H (hy.trans hu) hh).trans ?_
    exact (le_div_iff₀ hR').mpr (mul_le_mul_of_nonneg_left ht (mul_nonneg (Q.exception_nn _) H.hk.le))
  · intro Y hy hh
    exact L.good_density V H HW h0 hp hv hR ht (hy.trans hu)
      (fun i hi => hz i (hy hi)) (fun i hi => hd i (hy hi)) hh

end KiwiLean.R412.Bump.Charts
