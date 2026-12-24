module

public import KiwiLean.P26a.ExtendReduction

public section

/-!
# Rigidity from the original Artinian reduction

The sole external algebraic input below concerns the original parameter
field. The two-form field, algebra over that field, its presentation,
duality, constant tensors and generic anisotropy are all constructed.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

open GradedPencil PencilBridge TensorProduct Module MvPolynomial RigidityMatrix

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {Δ : Complex V} {d : ℕ}

/-- A regular Artinian reduction with the standard graded dualities
and anisotropy in the direction of the sum of the variables. All of
these properties are over a single characteristic-zero field F. -/
structure BaseReduction (Δ : Complex V) where
  F : Type u
  R : Type u
  n : Type u
  T : Type u
  [fieldF : Field F]
  [charF : CharZero F]
  [ringR : CommRing R]
  [algR : Algebra F R]
  [finiteR : FiniteDimensional F R]
  [indexR : Fintype n]
  [indexT : Fintype T]
  [ne : Nonempty n]
  θ : Fin 5 → V → F
  reg : Δ.Regular 5 θ
  P : Pieces F R
  Q : QuotientData Δ θ P
  B : Based n T P
  G : Gorenstein B
  sum : P.ell = ∑ v, Q.a v

/-- Extend the graded algebra to the rational function field in
the two sets of variables. -/
noncomputable def BaseReduction.extend (D : BaseReduction Δ) : SumReduction Δ := by
  obtain ⟨F, R, n, T, θ, reg, P, Q, B, G, sum⟩ := D
  let A := MvPolynomial (T ⊕ T) F
  let L := FractionRing A
  let t := Extension.basis L B.t
  let ell := t.equivFun.symm (fun i => algebraMap A L (X (.inl i)))
  let P' := Extension.pieces P ell
  let r := Extension.basis L B.r
  let tr := Extension.degree L B.deg
  let θ' (i : Fin 5) (v : V) := algebraMap F L (θ i v)
  have dim : finrank L P'.R = finrank L P'.S := by
    change finrank L (P.R.baseChange L) = finrank L (P.S.baseChange L)
    rw [Extension.dimension, Extension.dimension, B.dim]
  have graded (k : ℕ) : homogeneous (P := P') t k = (B.piece k).baseChange L :=
    Extension.homogeneous_change ell B.t k
  have lower (k) (hk : k ≤ 4) (x) (hx : x ∈ homogeneous (P := P') t k) : tr x = 0 := by
    rw [graded] at hx
    exact Extension.lower_degree (G.lower k hk) x hx
  have top (x) (hx : x ∈ homogeneous (P := P') t 5) : tr x = 0 → x = 0 := by
    rw [graded] at hx
    exact Extension.top_degree G.top x hx
  have sep (x : P'.T) (hx : ∀ b ∈ homogeneous (P := P') t 4,
      tr ((x : L ⊗[F] R) * b) = 0) : x = 0 := by
    rw [graded] at hx
    exact Extension.separate B.t G.separate x hx
  have outer : finrank L P'.T = finrank L (homogeneous (P := P') t 4) := by
    rw [graded]
    change finrank L (P.T.baseChange L) = _
    rw [Extension.dimension, Extension.dimension, G.dim]
  refine ⟨F, L, L ⊗[F] R, n, T, θ', Extension.regular reg, P',
    Extension.quotient ell Q, t, r, tr, dim, Extension.generated ell B, lower, top, sep, outer,
    ?_, ?_, fun i j k => B.deg (((B.t k : R) * B.r i) * B.r j), Extension.trace L B,
    B.t.equivFun P.ell, Extension.sum ell B Q sum, Extension.base_anisotropy B⟩
  · intro i
    exact congrFun (t.equivFun.apply_symm_apply _) i
  · intro i j k
    exact ⟨_, Extension.product_repr ell B i j k⟩

/-- The outstanding face-ring theorem and Karu–Xiao input for
four-dimensional homology spheres, over the original parameter field. -/
@[expose] def BaseInput : Prop :=
  ∀ {W : Type u} [DecidableEq W] [Fintype W] (Γ : Complex W),
    Complex.HomologySphere 5 Γ → Nonempty (BaseReduction Γ)

theorem BaseInput.toSum (input : BaseInput.{u}) : SumInput.{u} :=
  fun Δ h => (input Δ h).map BaseReduction.extend

theorem rigidity_of_base (input : BaseInput.{u}) (hd : 5 ≤ d)
    (h : Complex.HomologySphere d Δ) (small : Δ.Small) :
    GenericallyRigid Δ.Edge (d+1) ∧ (d+1) * Fintype.card V - (d+2).choose 2 ≤ Δ.edgeCount ∧
      g₁ V d ≤ Δ.g₂ d :=
  rigidity_of_sum input.toSum hd h small

#print axioms BaseReduction.extend
#print axioms rigidity_of_base

end KiwiLean.P26a.FaceRing
