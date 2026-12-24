import KiwiLean.R403Exchange
import KiwiLean.R403GramDomination

/-! # Extending a compressed column across an invariant-space inclusion

Given paired test operators (R,X), a column C satisfies
P X C = C J* R J. The positive defect of C*C from a scalar bound
commutes with every J* R J. Its square root gives precisely the
missing positive Gram kernel. This turns the rule
R J f ↦ X C f into a well-defined bounded linear map.
-/

set_option autoImplicit false

open Set Filter
open scoped Classical Ring Topology ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

local notation "adj" => ContinuousLinearMap.adjoint

variable {F G H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- We need products and adjoints, but not sums or norm closure. -/
structure PairedTests (test : (G →L[ℂ] G) → (H →L[ℂ] H) → Prop) : Prop where
  ident : test 1 1
  mul : ∀ R X S Y, test R X → test S Y → test (R * S) (X * Y)
  adjoint : ∀ R X, test R X → test (adj R) (adj X)

namespace PairedTests

variable {test : (G →L[ℂ] G) → (H →L[ℂ] H) → Prop}
    {J : F →L[ℂ] G} {P : H →L[ℂ] H} {C : F →L[ℂ] H}

/-- Operator identity needed only on the range of C. -/
def Compression (test : (G →L[ℂ] G) → (H →L[ℂ] H) → Prop)
    (J : F →L[ℂ] G) (P : H →L[ℂ] H) (C : F →L[ℂ] H) : Prop :=
  ∀ R X, test R X → ∀ f, P (X (C f)) = C (adj J (R (J f)))

private theorem sandwich (hp : IsStarProjection P) (hpc : P ∘L C = C)
    (h : Compression test J P C) {R X} (hx : test R X) :
    adj C ∘L X ∘L C = (adj C ∘L C) * (adj J ∘L R ∘L J) := by
  have he : adj C ∘L P = adj C := by
    have hh := congrArg (fun V : F →L[ℂ] H => adj V) hpc
    rw [ContinuousLinearMap.adjoint_comp,← ContinuousLinearMap.star_eq_adjoint P,
      hp.isSelfAdjoint.star_eq] at hh
    exact hh
  ext1 f
  change adj C (X (C f)) = adj C (C (adj J (R (J f))))
  exact (congrArg (fun W : H →L[ℂ] F => W (X (C f))) he.symm).trans
    (congrArg (adj C) (h R X hx f))

theorem defect_commutes (ht : PairedTests test) (hp : IsStarProjection P)
    (hpc : P ∘L C = C) (h : Compression test J P C) {R X} (hx : test R X) :
    Commute (adj C ∘L C) (adj J ∘L R ∘L J) := by
  have hs := sandwich hp hpc h (ht.adjoint R X hx)
  have he := congrArg star hs
  rw [star_mul] at he
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_assoc] at he
  exact (sandwich hp hpc h hx).symm.trans he

theorem slack_gram (ht : PairedTests test) (hp : IsStarProjection P)
    (hpc : P ∘L C = C) (h : Compression test J P C) :
    ∃ (c : ℝ) (D : F →L[ℂ] F), 0 ≤ c ∧
      ∀ R X S Y, test R X → test S Y → ∀ f g,
        ⟪X (C f),Y (C g)⟫ + ⟪R (J (D f)),S (J (D g))⟫ =
          (c:ℂ) * ⟪R (J f),S (J g)⟫ := by
  let B := adj C ∘L C
  have hB : IsSelfAdjoint B := by
    rw [IsSelfAdjoint,ContinuousLinearMap.star_eq_adjoint]
    dsimp only [B]
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  let K := algebraMap ℝ (F →L[ℂ] F) ‖B‖ - B
  have hk : 0 ≤ K := sub_nonneg.mpr (IsSelfAdjoint.le_algebraMap_norm_self B hB)
  let D := CFC.sqrt K
  have hd : adj D = D := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (CFC.sqrt_nonneg K).star_eq
  have he : D * D = K := CFC.sqrt_mul_sqrt_self K hk
  refine ⟨‖B‖,D,norm_nonneg _,?_⟩
  intro R X S Y hx hy f g
  let U := adj J ∘L (adj R * S) ∘L J
  have hr := ht.mul _ _ _ _ (ht.adjoint _ _ hx) hy
  have hco : Commute B U := ht.defect_commutes hp hpc h hr
  have hsc : Commute (algebraMap ℝ (F →L[ℂ] F) ‖B‖) U := Algebra.commutes _ _
  have hc : Commute K U := hsc.sub_left hco
  have hu : Commute D U := hc.cfcₙ_nnreal NNReal.sqrt
  have h₁ : ⟪X (C f),Y (C g)⟫ = ⟪f,B (U g)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun V : F →L[ℂ] F => ⟪f,V g⟫) (sandwich hp hpc h hr)
  have h₂ : ⟪R (J (D f)),S (J (D g))⟫ = ⟪f,K (U g)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.adjoint_inner_right,hd]
    change ⟪f,D (U (D g))⟫ = _
    rw [← mul_apply_eq_comp U,← hu.eq,mul_apply_eq_comp,
      ← mul_apply_eq_comp D,he]
  have h₃ : ⟪R (J f),S (J g)⟫ = ⟪f,U g⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [h₁,h₂,h₃,← inner_add_right,← add_apply,
    show B+K = algebraMap ℝ (F →L[ℂ] F) ‖B‖ from add_sub_cancel _ _]
  rw [Algebra.algebraMap_eq_smul_one,smul_apply,one_apply_eq_self,
    ← Complex.coe_smul,inner_smul_right]

end PairedTests
end KiwiLean.R403
