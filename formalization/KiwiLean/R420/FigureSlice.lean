module

public import KiwiLean.R420.FigureKernel
public import KiwiLean.R420.LocalToGlobal

/-! # Vertex figure as a quotient preserving the support class -/
public section
noncomputable section
namespace KiwiLean.R420.Figure
open P26a.FaceRing P26a.FaceRing.Canonical P26a.FaceRing.Stars MvPolynomial Origin
set_option autoImplicit false

variable {V : Type*} [DecidableEq V] [Fintype V] {d e : ℕ} {θ : Fin d → V → ℝ} {v : V}
    {Δ : Complex V} {x : V → ℝ} [Fintype (Δ.Neighbors v)] {φ : Fin e → Δ.Neighbors v → ℝ}
    (pk : Peak v x)
    (hx : x ∈ Submodule.span ℝ (Set.range θ))
    (m : (Submodule.span ℝ (Set.range θ)).map (restrict Δ v x) = Submodule.span ℝ (Set.range φ))
local notation "I" => Stars.reduced Δ (singleton v) θ
local notation "J" => Complex.reduced (Δ.link v) φ
local notation "A" => Canonical.Ring Δ θ
local notation "R" => Canonical.Ring (Δ.link v) φ
local notation "P" => Canonical.project Δ θ
local notation "Q" => Canonical.project (Δ.link v) φ

local notation "f" => Figure.project pk m

theorem on_form (b : V → ℝ) :
    f (descend Δ θ b) = descend (Δ.link v) φ (restrict Δ v x b) :=
  congrArg (Canonical.project (Δ.link v) φ) (down_form Δ pk b)

theorem support : f (descend Δ θ 1) = descend (Δ.link v) φ 1 := by
  rw [on_form,one pk]

private theorem linear_forms {W : Type*} [Fintype W] {n : ℕ} {D : Complex W}
    {ψ : Fin n → W → ℝ} {a : Canonical.Ring D ψ} (ha : a ∈ linear D ψ) :
    ∃ b, descend D ψ b = a := by
  rw [← pow_one (linear D ψ),← component] at ha
  obtain ⟨q,hq,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := form_exists hq
  exact ⟨b,rfl⟩

theorem onto : (linear Δ θ).map (f).toLinearMap = linear (Δ.link v) φ := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,rfl⟩ := linear_forms ha
    rw [AlgHom.toLinearMap_apply,on_form]
    exact Section.form_linear _
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let c := 1 - x i.val
  refine ⟨c • vertex Δ θ i.val,Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i.val)),?_⟩
  rw [map_smul]
  change c • Q (down Δ v x (X i.val)) = Q (X i)
  rw [down,AlgHom.comp_apply,substitute_neighbor,scale,aeval_X,map_smul]
  exact smul_inv_smul₀ (pos pk i).ne' _

omit [Fintype (Δ.Neighbors v)] in
theorem nonzero (z : Centered θ) : vertex Δ θ v ≠ 0 := by
  intro h
  have eq : form (Pi.single v (1:ℝ)) = X v := by simp [form,Pi.single_apply,ite_smul]
  have mem : Pi.single v (1:ℝ) ∈ Submodule.span ℝ (Set.range θ) := by
    rw [← form_mem_iff (Δ:=Δ),eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  have e := z _ mem (by intro i; simp [Pi.single_apply]; split <;> norm_num)
  simpa using congrFun e v

include hx in
theorem slice (z : Centered θ) :
    Section.Slice (linear Δ θ) (linear (Δ.link v) φ) f (vertex Δ θ v) :=
  ⟨onto pk m, Submodule.subset_span (Set.mem_range_self v),nonzero z,annihilate pk hx m⟩

#print axioms slice
end KiwiLean.R420.Figure
