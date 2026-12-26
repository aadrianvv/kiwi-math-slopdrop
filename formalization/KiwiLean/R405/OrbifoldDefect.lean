import KiwiLean.R405.GoodWeights

/-! # R405: Euler defect of a rational sphere map with marked points

The only geometric data used here are the ordinary finite fibers with their
local degrees, the finite critical set, and the unweighted sphere Riemann--Hurwitz
formula. The weighted identity and its zero-defect criterion are proved, not assumed.
Away from finitely many indices all summands vanish identically. -/

namespace KiwiLean.R405
open Set

/-- Finite branching data extracted from a nonconstant rational map on the sphere. -/
structure SphereBranchData {X : Type*} (g : X → X) where
  degree : ℕ
  degree_ge : 2 ≤ degree
  e : X → ℕ
  epos : ∀ x, 0 < e x
  fiber : X → Finset X
  mem_fiber : ∀ x y, x ∈ fiber y ↔ g x = y
  fiber_degree : ∀ y, ∑ x ∈ fiber y, e x = degree
  critical : Finset X
  unramified : ∀ x ∉ critical, e x = 1
  hurwitz : (∑ x ∈ critical, ((e x : ℝ) - 1)) = 2 * degree - 2

section
variable {X : Type*} {g : X → X} (H : SphereBranchData g)

/-- Simultaneous accounting for all marked fibers; the sum is taken in the actual
source and the degree is paid *once* per target point. -/
theorem weighted_fiber_debit (c : X → ℝ) (T S : Finset X) (hoff : ∀ y ∉ T, c y = 0)
    (hcover : ∀ y ∈ T, H.fiber y ⊆ S) :
    (∑ x ∈ S, (H.e x : ℝ) * c (g x)) = (H.degree : ℝ) * ∑ y ∈ T, c y := by
  classical
  calc
    _ = ∑ x ∈ S, ∑ y ∈ T, (if g x = y then (H.e x : ℝ) * c y else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hh : g x ∈ T
      · simp [hh]
      · simp [hh, hoff _ hh]
    _ = ∑ y ∈ T, ∑ x ∈ S, (if g x = y then (H.e x : ℝ) * c y else 0) := Finset.sum_comm
    _ = ∑ y ∈ T, (H.degree : ℝ) * c y := by
      apply Finset.sum_congr rfl
      intro y hy
      have hf : S.filter (fun x => g x = y) = H.fiber y := by
        ext x
        rw [Finset.mem_filter, H.mem_fiber]
        exact ⟨And.right, fun hh => ⟨hcover y hy ((H.mem_fiber x y).mpr hh), hh⟩⟩
      rw [← Finset.sum_filter, hf, ← Finset.sum_mul]
      have hd : (∑ x ∈ H.fiber y, (H.e x : ℝ)) = H.degree := by
        exact_mod_cast H.fiber_degree y
      rw [hd]
    _ = _ := (Finset.mul_sum ..).symm

/-- Sphere orbifold characteristic, with no rationalization of local degree divisibility.
`S` can include extra zero terms (e.g. a chosen point where strict defect is tested). -/
theorem orbifold_defect_identity (u : X → ℕ) (hu : (marks u).Finite)
    (S : Finset X) (hcrit : H.critical ⊆ S) (hmark : hu.toFinset ⊆ S)
    (hcover : ∀ y ∈ hu.toFinset, H.fiber y ⊆ S) :
    ((H.degree : ℝ) - 1) * orbChi u hu =
      ∑ x ∈ S, ((H.e x : ℝ) / u (g x) - 1 / u x) := by
  classical
  let c (x : X) : ℝ := 1 - 1 / u x
  have hoff (x : X) (hx : x ∉ hu.toFinset) : c x = 0 := by
    have hh : u x = 1 := by by_contra hn; exact hx (hu.mem_toFinset.mpr hn)
    simp [c, hh]
  have hsumc : (∑ x ∈ S, c x) = ∑ x ∈ hu.toFinset, c x :=
    (Finset.sum_subset hmark fun x _ hx => hoff x hx).symm
  have hsumram : (∑ x ∈ S, ((H.e x : ℝ) - 1)) = 2 * H.degree - 2 := by
    rw [← H.hurwitz]
    exact (Finset.sum_subset hcrit fun x _ hx => by simp [H.unramified x hx]).symm
  have hdebit := weighted_fiber_debit H c hu.toFinset S hoff hcover
  have heq : (∑ x ∈ S, ((H.e x : ℝ) / u (g x) - 1 / u x)) =
      (∑ x ∈ S, ((H.e x : ℝ) - 1)) + (∑ x ∈ S, c x) -
        ∑ x ∈ S, (H.e x : ℝ) * c (g x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [c]
    ring
  rw [heq, hsumram, hsumc, hdebit]
  change ((H.degree : ℝ) - 1) * (2 - ∑ x ∈ hu.toFinset, c x) = _
  ring

/-- Equality in the orbifold Euler inequality is possible precisely when the
multiplicative local degree constraint is saturated everywhere. -/
theorem positive_chi_iff_nonsaturation (u : X → ℕ) (hu : (marks u).Finite)
    (hp : ∀ x, 0 < u x) (hcompat : Compatible g H.e u) :
    0 < orbChi u hu ↔ ∃ x, u (g x) ≠ H.e x * u x := by
  classical
  let T := hu.toFinset
  let S := H.critical ∪ T ∪ T.biUnion H.fiber
  have hc : H.critical ⊆ S := fun x hx => Finset.mem_union.mpr (Or.inl (Finset.mem_union_left _ hx))
  have hm : T ⊆ S := fun x hx => Finset.mem_union.mpr (Or.inl (Finset.mem_union_right _ hx))
  have hf (y : X) (hy : y ∈ T) : H.fiber y ⊆ S := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hx⟩)
  let a (x : X) : ℝ := (H.e x : ℝ) / u (g x) - 1 / u x
  have hau (x : X) : 0 ≤ a x := by
    have hx : u (g x) ≤ H.e x * u x := Nat.le_of_dvd (Nat.mul_pos (H.epos x) (hp x)) (hcompat x)
    have h₁ : 0 < (u x : ℝ) := by exact_mod_cast hp x
    have h₂ : 0 < (u (g x) : ℝ) := by exact_mod_cast hp (g x)
    exact sub_nonneg.mpr ((div_le_div_iff₀ h₁ h₂).2 (by simpa using (show (u (g x) : ℝ) ≤ H.e x * (u x : ℝ) by exact_mod_cast hx)))
  have heq (x : X) : a x = 0 ↔ u (g x) = H.e x * u x := by
    have h₁ : (u x : ℝ) ≠ 0 := by exact_mod_cast (hp x).ne'
    have h₂ : (u (g x) : ℝ) ≠ 0 := by exact_mod_cast (hp (g x)).ne'
    change (_ - _ = 0) ↔ _
    rw [sub_eq_zero, div_eq_div_iff h₂ h₁, one_mul, eq_comm]
    exact_mod_cast Iff.rfl
  have hd : 0 < (H.degree : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ H.degree := by exact_mod_cast H.degree_ge
    linarith
  constructor
  · intro hpos
    by_contra! h
    have hid := orbifold_defect_identity H u hu S hc hm hf
    have hz : (∑ x ∈ S, a x) = 0 := Finset.sum_eq_zero fun x _ => (heq x).mpr (h x)
    exact (mul_pos hd hpos).ne' (hid.trans hz)
  · rintro ⟨x, hx⟩
    let W := insert x S
    have hsw : S ⊆ W := Finset.subset_insert _ _
    have hid := orbifold_defect_identity H u hu W (hc.trans hsw) (hm.trans hsw)
      (fun y hy => (hf y hy).trans hsw)
    have hax : 0 < a x := lt_of_le_of_ne (hau x) (Ne.symm (fun ha => hx ((heq x).mp ha)))
    have hh : 0 < ∑ y ∈ W, a y :=
      Finset.sum_pos' (fun y _ => hau y) ⟨x, Finset.mem_insert_self _ _, hax⟩
    exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hh)

#print axioms positive_chi_iff_nonsaturation
end
end KiwiLean.R405
