module

public import KiwiLean.R420.RowLift
public import KiwiLean.R420.Lift

/-! # A bilinear choice of fixed representatives

A single linear section on the image of the degree-two presentation
simultaneously lifts every product of two invisible rows. -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open Filter Topology
set_option autoImplicit false

variable {ι T V D E : Type*} [AddCommGroup T] [Module ℝ T]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]

theorem symmetric_section (f : E →ₗ[ℝ] D) (g : T →ₗ[ℝ] T →ₗ[ℝ] D)
    (sym : ∀ x y, g x y = g y x) (im : ∀ x y, g x y ∈ LinearMap.range f) :
    ∃ C : T →ₗ[ℝ] T →ₗ[ℝ] E, (∀ x y, C x y = C y x) ∧ ∀ x y, f (C x y) = g x y := by
  obtain ⟨s,h⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let G := LinearMap.mk₂ ℝ (fun x y => (⟨g x y,im x y⟩ : LinearMap.range f))
    (by intros; apply Subtype.ext; simp) (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp) (by intros; apply Subtype.ext; simp)
  refine ⟨G.compr₂ s,fun x y => congrArg s (Subtype.ext (sym x y)),fun x y => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun h (G x y))

variable [Fintype ι] {L : Submodule ℝ (V → ℝ)}
    (B : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] D) (p : ι → V → ℝ) (o : ι → ℝ)

@[expose] def present (L : Submodule ℝ (V → ℝ)) : (L × (ι → L)) →ₗ[ℝ] D where
  toFun c := B 1 c.1.val + angular B p 1 o (fun i => (c.2 i).val)
  map_add' := by intros; simp only [angular,Prod.fst_add,Prod.snd_add,Pi.add_apply,
                   Submodule.coe_add,map_add,Finset.sum_add_distrib]; abel
  map_smul' := by intros; simp [angular,smul_add]; rw [← Finset.smul_sum,Finset.sum_sub_distrib]

theorem represent (z : T →ₗ[ℝ] L) (hp : ∀ i, p i ∈ L) (hl : 1 ∈ L)
    (sym : ∀ a b, B a b = B b a)
    (near : ∀ᶠ u in 𝓝 o, Cancels B p 1 u ∧ ∀ x y,
      ∃ w ∈ L, ∃ s, B (z x).val (z y).val = B 1 w + angular B p 1 u s) :
    ∃ C : T →ₗ[ℝ] T →ₗ[ℝ] (L × (ι → L)), (∀ x y, C x y = C y x) ∧
      ∀ x y, present B p o L (C x y) = B (z x).val (z y).val := by
  let g := LinearMap.mk₂ ℝ (fun x y => B (z x).val (z y).val)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  apply symmetric_section (present B p o L) g (fun _ _ => sym _ _)
  intro x y
  obtain ⟨w,hw,s,e⟩ := near.self_of_nhds.2 x y
  have hs := lift_coefficients B p 1 hp hl (near.mono fun _ k => ⟨k.1,k.2 x y⟩) hw e
  exact ⟨(⟨w,hw⟩,fun i => ⟨s i,hs i⟩),e.symm⟩

#print axioms represent
end KiwiLean.R420.Origin
