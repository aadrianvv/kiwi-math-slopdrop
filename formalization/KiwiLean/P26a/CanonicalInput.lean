module

public import KiwiLean.P26a.CanonicalDuality

public section

/-!
# Reduction to the two external face-ring results

The objects in the assumptions are now canonical. Take one independent
coefficient for each parameter and vertex over the rationals. Work in
the quotient of the polynomial ring by all nonfaces and the five
parameter forms. No bases, coordinate extensions, degree functionals
or matrix hypotheses appear in the external inputs.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Canonical

open GradedPencil PencilBridge Module MvPolynomial RigidityMatrix

universe u

variable {V F : Type u} [Field F] [CharZero F] [DecidableEq V] [Fintype V]
    {Δ : Complex V} {θ : Fin 5 → V → F} {d : ℕ}

/-- The degree-two sum-of-variables assertion of Karu–Xiao. -/
@[expose] def SumAnisotropy (Δ : Complex V) (θ : Fin 5 → V → F) : Prop :=
  ∀ x ∈ linear Δ θ ^ 2, ((∑ v, vertex Δ θ v) * x) * x = 0 → x = 0

/-- Only the regular sequence, Artinianity, and the degree-five socle
facts from the standard face-ring theorem. -/
structure Standard (Δ : Complex V) (θ : Fin 5 → V → F) : Prop where
  regular : Δ.Regular 5 θ
  artinian : FiniteDimensional F (Ring Δ θ)
  top : finrank F (linear Δ θ ^ 5 : Submodule F (Ring Δ θ)) = 1
  lower : NoLowerSocle (linear Δ θ)

omit [CharZero F] [DecidableEq V] in
private theorem anisotropic (h : SumAnisotropy Δ θ) (tr : Ring Δ θ →ₗ[F] F)
    (top : ∀ a ∈ linear Δ θ ^ 5, tr a = 0 → a = 0) : Anisotropic (pieces Δ θ) tr := by
  intro x hx
  apply Subtype.ext
  apply h _ x.property
  have eq : ((pieces Δ θ).ell : Ring Δ θ) = ∑ v, vertex Δ θ v := by
    change ((∑ v, var Δ θ v : linear Δ θ) : Ring Δ θ) = _
    rw [Submodule.coe_sum]
    rfl
  rw [← eq]
  apply top _ _ hx
  have hh : ((pieces Δ θ).ell : Ring Δ θ) * x ∈ linear Δ θ ^ 3 :=
    (pieces Δ θ).tr _ _
  rw [pow_add (linear Δ θ) 3 2]
  exact Submodule.mul_mem_mul hh x.property

omit [DecidableEq V] in
theorem construct (h : Standard Δ θ) (anis : SumAnisotropy Δ θ) :
    Nonempty (BaseReduction Δ) := by
  let _ := h.artinian
  obtain ⟨tr, low, top⟩ := trace_exists h.top
  have nt : linear Δ θ ^ 5 ≠ ⊥ := by
    intro eq
    have H := h.top
    rw [eq, finrank_bot] at H
    contradiction
  let _ := middle_nontrivial Δ θ nt
  let P := pieces Δ θ
  let T := Free.ChooseBasisIndex F P.T
  let n := Free.ChooseBasisIndex F P.R
  let t : Basis T F P.T := Free.chooseBasis F P.T
  let r : Basis n F P.R := Free.chooseBasis F P.R
  let B : Based n T P := ⟨t, r, tr, anisotropic anis tr top,
    dimension_eq h.lower top (i := 2) (j := 3) rfl, generated Δ θ t⟩
  have piece (k) : B.piece k = linear Δ θ ^ k := basis_component Δ θ t k
  have G : Gorenstein B := by
    constructor
    · intro k hk
      rw [piece]
      exact low k hk
    · rw [piece]
      exact top
    · intro x hx
      rw [piece] at hx
      apply Subtype.ext
      exact separate h.lower top (i := 1) (j := 4) rfl x (by rw [pow_one]; exact x.property) hx
    · rw [piece]
      have dim := dimension_eq h.lower top (i := 1) (j := 4) rfl
      rw [pow_one] at dim
      exact dim
  exact ⟨⟨F, Ring Δ θ, n, T, θ, h.regular, P, data Δ θ, B, G, rfl⟩⟩

abbrev ParameterField (V : Type u) := FractionRing (MvPolynomial (Fin 5 × V) ℚ)

@[expose] noncomputable def parameters (V : Type u) : Fin 5 → V → ParameterField V :=
  fun i v => algebraMap (MvPolynomial (Fin 5 × V) ℚ) (ParameterField V) (X (i,v))

/-- The outstanding regularity and duality input. -/
@[expose] def FaceRingTheorem : Prop :=
  ∀ {W : Type u} [DecidableEq W] [Fintype W] (Γ : Complex W),
    Complex.HomologySphere 5 Γ → Standard Γ (parameters W)

/-- The outstanding anisotropy input. -/
@[expose] def KaruXiao : Prop :=
  ∀ {W : Type u} [DecidableEq W] [Fintype W] (Γ : Complex W),
    Complex.HomologySphere 5 Γ → SumAnisotropy Γ (parameters W)

theorem base_input (fr : FaceRingTheorem.{u}) (kx : KaruXiao.{u}) : BaseInput.{u} :=
  fun Γ h => construct (fr Γ h) (kx Γ h)

theorem rigidity (fr : FaceRingTheorem.{u}) (kx : KaruXiao.{u})
    (hd : 5 ≤ d) (h : Complex.HomologySphere d Δ) (small : Δ.Small) :
    GenericallyRigid Δ.Edge (d+1) ∧ (d+1) * Fintype.card V - (d+2).choose 2 ≤ Δ.edgeCount ∧
      g₁ V d ≤ Δ.g₂ d :=
  rigidity_of_base (base_input fr kx) hd h small

#print axioms construct
#print axioms rigidity

end KiwiLean.P26a.FaceRing.Canonical
