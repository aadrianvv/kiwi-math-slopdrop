import KiwiLean.Nill.Wave1_1FaceLatticeModel

open Set
open scoped Pointwise
namespace KiwiLean.Wave1_1

/-- An integral affine chart for the parent face preserves counts of
every subset, so it can be reused on any subface. -/
theorem affine_intrinsic_chart_counts {E K I : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) (p : E) (A : Module.Basis K ℝ E)
    (B : Module.Basis I ℝ W) (hp : p ∈ Submodule.span ℤ (range A))
    (hB : ∀ x : W, x ∈ Submodule.span ℤ (range B) ↔
      (x:E) + p ∈ Submodule.span ℤ (range A)) (S : Set W) (k : ℕ) :
    let T := W.subtype.toAffineMap + AffineMap.const ℝ W p
    Nat.card {x : Submodule.span ℤ (range B) // (x:W) ∈ (k:ℝ) • S} =
    Nat.card {x : Submodule.span ℤ (range A) // (x:E) ∈ (k:ℝ) • (T '' S)} := by
  let L := Submodule.span ℤ (range A)
  let L' := Submodule.span ℤ (range B)
  let T : W →ᵃ[ℝ] E := W.subtype.toAffineMap + AffineMap.const ℝ W p
  have he (x : W) : T x = (x:E) + p := rfl
  change Nat.card {x : L' // (x:W) ∈ (k:ℝ) • S} = Nat.card {x : L // (x:E) ∈ (k:ℝ) • (T '' S)}
  have hanchor : (k : ℝ) • p ∈ L := by
    rw [Nat.cast_smul_eq_nsmul]
    exact L.nsmul_mem (hp) _
  have hlat (x : W) : x ∈ L' ↔ (x:E) + (k:ℝ) • p ∈ L := by
    constructor
    · intro hx
      have hx' := L.sub_mem ((hB x).mp hx) (hp)
      rw [add_sub_cancel_right] at hx'
      exact L.add_mem hx' hanchor
    · intro hx
      have hx' := L.sub_mem hx hanchor
      rw [add_sub_cancel_right] at hx'
      exact (hB x).mpr (L.add_mem hx' (hp))
  let A0 := {x : L' // (x : W) ∈ (k:ℝ) • S}
  let C := {x : L // (x : E) ∈ (k:ℝ) • (T '' S)}
  let φ (x : A0) : C := by
    refine ⟨⟨(x.val.val:E) + (k:ℝ) • p, (hlat x.val.val).mp x.val.property⟩, ?_⟩
    obtain ⟨y,hy,hy'⟩ := x.property
    have H : T y ∈ (T '' S) := ⟨y,hy,rfl⟩
    refine ⟨T y,H,?_⟩
    change (k:ℝ) • y = x.val.val at hy'
    change (k:ℝ) • T y = (x.val.val:E) + (k:ℝ) • p
    rw [← hy',he, smul_add]
    rfl
  have hinj : Function.Injective φ := by
    intro x y H
    have H' := congrArg (fun z : C => (z.val:E)) H
    change (x.val.val:E) + (k:ℝ) • p = (y.val.val:E) + (k:ℝ) • p at H'
    exact Subtype.ext (Subtype.ext (Subtype.ext (add_right_cancel H')))
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨y,hy,hy'⟩ := z.property
    obtain ⟨x,hx,hxy⟩ := hy
    have H : ((k:ℝ) • x : W) ∈ L' := by
      apply (hlat _).mpr
      change (k:ℝ) • y = (z.val:E) at hy'
      have hh : ((k:ℝ) • x : W).val + (k:ℝ) • p = (k:ℝ) • T x := by
        rw [he, smul_add]
        rfl
      rw [hh, hxy, hy']
      exact z.val.property
    let i : A0 := ⟨⟨(k:ℝ) • x,H⟩,⟨x,hx,rfl⟩⟩
    refine ⟨i, Subtype.ext (Subtype.ext ?_)⟩
    change (k:ℝ) • (x:E) + (k:ℝ) • p = (z.val:E)
    rw [← smul_add, ← he, hxy]
    exact hy'
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj,hsurj⟩)


#print axioms affine_intrinsic_chart_counts
end KiwiLean.Wave1_1
