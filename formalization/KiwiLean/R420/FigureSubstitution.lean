module

public import KiwiLean.R420.FigureFrame
public import KiwiLean.P26a.SocleLink

/-! # Substitution and rescaling for the figure coordinates -/
public section
noncomputable section
namespace KiwiLean.R420.Figure
open P26a.FaceRing P26a.FaceRing.Stars MvPolynomial
set_option autoImplicit false

variable {W : Type*}

@[expose] def scale (c : W → ℝ) : MvPolynomial W ℝ →ₐ[ℝ] MvPolynomial W ℝ :=
  aeval fun i => c i • X i

theorem scale_ideal (D : Complex W) (c : W → ℝ) {p : MvPolynomial W ℝ}
    (h : p ∈ D.ideal ℝ) : scale c p ∈ D.ideal ℝ := by
  suffices le : D.ideal ℝ ≤ Ideal.comap (scale c) (D.ideal ℝ) from le h
  apply Complex.ideal_le
  intro s hs
  change scale c (mon ℝ s) ∈ D.ideal ℝ
  simp only [scale,mon,map_prod,aeval_X,← C_mul',Finset.prod_mul_distrib]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s,hs.1,rfl⟩)

variable {V : Type*} [DecidableEq V] (Δ : Complex V) (v : V) (x : V → ℝ)
  [Fintype (Δ.Neighbors v)]

@[expose] def down : MvPolynomial V ℝ →ₐ[ℝ] MvPolynomial (Δ.Neighbors v) ℝ :=
  (scale (fun i : Δ.Neighbors v => (1 - x i.val)⁻¹)).comp (substitute Δ v x)

@[expose] def up : MvPolynomial (Δ.Neighbors v) ℝ →ₐ[ℝ] MvPolynomial V ℝ :=
  (liftLink Δ v).comp (scale (fun i : Δ.Neighbors v => 1 - x i.val))

variable {v x} (pk : Peak v x)
include pk

theorem inverse (p : MvPolynomial V ℝ) :
    up Δ v x (down Δ v x p) = liftLink Δ v (substitute Δ v x p) := by
  have e : (scale (fun i : Δ.Neighbors v => 1 - x i.val)).comp
      (scale (fun i : Δ.Neighbors v => (1 - x i.val)⁻¹)) = AlgHom.id ℝ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,scale,scale,aeval_X,map_smul,aeval_X,inv_smul_smul₀ (pos pk i).ne']
    rfl
  exact congrArg (liftLink Δ v) (DFunLike.congr_fun e (substitute Δ v x p))

variable [Fintype V]
theorem down_form (b : V → ℝ) : down Δ v x (form b) = form (restrict Δ v x b) := by
  rw [down,AlgHom.comp_apply,substitute_form,form,map_sum,form]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,scale,aeval_X,smul_smul]
  simp [row,pk.apex,restrict,div_eq_mul_inv,sub_eq_add_neg]

omit pk [Fintype V] in
theorem down_ideal {p : MvPolynomial V ℝ} (h : p ∈ Δ.ideal ℝ) :
    down Δ v x p ∈ (Δ.link v).ideal ℝ := by
  apply scale_ideal
  rw [← ideal_empty] at h ⊢
  exact substitute_ideal Δ v ∅ x (Stars.mono (Finset.empty_subset _) h)

omit pk [Fintype V] [Fintype (Δ.Neighbors v)] in
theorem up_ideal {p : MvPolynomial (Δ.Neighbors v) ℝ} (h : p ∈ (Δ.link v).ideal ℝ) :
    up Δ v x p ∈ Stars.ideal Δ ℝ {v} := by
  have e := scale_ideal _ (fun i : Δ.Neighbors v => 1 - x i.val) h
  rw [← ideal_empty] at e
  simpa [join,up] using lift_ideal Δ v ∅ e

#print axioms down_form
end KiwiLean.R420.Figure
