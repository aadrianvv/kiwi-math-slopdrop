import KiwiLean.R403CompressionGram

/-! # The compression extension and its character adjoint

Only the density of paired translates of the invariant inclusion is
required. Multiplicativity gives the two test-intertwining laws. The
extension also intertwines any simultaneous normalizer of the tests.
-/

set_option autoImplicit false

open Set Filter
open scoped Classical Ring Topology ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.PairedTests

local notation "adj" => ContinuousLinearMap.adjoint

variable {F G H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {test : (G →L[ℂ] G) → (H →L[ℂ] H) → Prop}
    {J : F →L[ℂ] G} {P : H →L[ℂ] H} {C : F →L[ℂ] H}
    {U : G →L[ℂ] H}

def Total (test : (G →L[ℂ] G) → (H →L[ℂ] H) → Prop)
    (J : F →L[ℂ] G) : Prop :=
  ∀ W : Submodule ℂ G, IsClosed (W : Set G) →
    (∀ R X, test R X → ∀ f, R (J f) ∈ W) → ∀ g, g ∈ W

def Extends (test : (G →L[ℂ] G) → (H →L[ℂ] H) → Prop)
    (J : F →L[ℂ] G) (C : F →L[ℂ] H) (U : G →L[ℂ] H) : Prop :=
  ∀ R X, test R X → ∀ f, U (R (J f)) = X (C f)

theorem extend (ht : PairedTests test) (hd : Total test J)
    (hp : IsStarProjection P) (hpc : P ∘L C = C) (h : Compression test J P C) :
    ∃ U : G →L[ℂ] H, Extends test J C U := by
  let ι := {p : (G →L[ℂ] G) × (H →L[ℂ] H) // test p.1 p.2} × F
  let u := fun i : ι => i.1.val.1 (J i.2)
  let v := fun i : ι => i.1.val.2 (C i.2)
  obtain ⟨c,D,hc,hD⟩ := ht.slack_gram hp hpc h
  let w := fun i : ι => i.1.val.1 (J (D i.2))
  have he (i j : ι) : ⟪v i,v j⟫ + ⟪w i,w j⟫ = (c:ℂ) * ⟪u i,u j⟫ :=
    hD _ _ _ _ i.1.property j.1.property i.2 j.2
  have hh : (Submodule.span ℂ (range u)).topologicalClosure = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    apply hd _ (Submodule.isClosed_topologicalClosure _)
    intro R X hx f
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span (mem_range_self (f := u) (⟨(R,X),hx⟩,f))
  obtain ⟨A,hA⟩ := Joint.dominated_extension hh hc he
  exact ⟨A,fun R X hx f => hA (⟨(R,X),hx⟩,f)⟩

omit [CompleteSpace F] [CompleteSpace G] [CompleteSpace H] in
theorem Total.eq (hd : Total test J) {A B : G →L[ℂ] H}
    (he : ∀ R X, test R X → ∀ f, A (R (J f)) = B (R (J f))) : A = B := by
  ext1 g
  apply sub_eq_zero.mp
  exact hd (A-B).ker (A-B).isClosed_ker
    (fun R X hx f => sub_eq_zero.mpr (he R X hx f)) g

theorem Extends.adjoint_projection (hu : Extends test J C U) (hd : Total test J)
    (hp : IsStarProjection P) (h : Compression test J P C) (x : H) :
    adj U (P x) = J (adj C x) := by
  apply ext_inner_right ℂ
  intro g
  let W := (ℂ ∙ (adj U (P x) - J (adj C x)))ᗮ
  have hw : g ∈ W := by
    apply hd W (Submodule.isClosed_orthogonal _)
    intro R X hx f
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left]
    rw [ContinuousLinearMap.adjoint_inner_left,hu _ _ hx,
      ← ContinuousLinearMap.adjoint_inner_right J,
      ContinuousLinearMap.adjoint_inner_left C,← ContinuousLinearMap.adjoint_inner_right P,
      ← ContinuousLinearMap.star_eq_adjoint P,hp.isSelfAdjoint.star_eq,h _ _ hx,sub_self]
  rwa [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left,sub_eq_zero] at hw

omit [CompleteSpace F] in
theorem Extends.base (hu : Extends test J C U) (ht : PairedTests test) (f : F) :
    U (J f) = C f := hu 1 1 ht.ident f

omit [CompleteSpace F] in
theorem Extends.intertwines (hu : Extends test J C U) (ht : PairedTests test)
    (hd : Total test J) {R X} (hx : test R X) : U ∘L R = X ∘L U := by
  apply hd.eq
  intro S Y hy f
  change U (R (S (J f))) = X (U (S (J f)))
  rw [hu _ _ hy]
  exact hu _ _ (ht.mul _ _ _ _ hx hy) f

omit [CompleteSpace F] in
theorem Extends.intertwines_adj (hu : Extends test J C U) (ht : PairedTests test)
    (hd : Total test J) {R X} (hx : test R X) : adj U ∘L X = R ∘L adj U := by
  have he := congrArg (fun V : G →L[ℂ] H => adj V)
    (hu.intertwines ht hd (ht.adjoint _ _ hx))
  simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint] using he.symm

omit [CompleteSpace F] [CompleteSpace G] [CompleteSpace H] in
theorem Extends.normalizer (hu : Extends test J C U) (hd : Total test J)
    {r : F →L[ℂ] F} {s : G →L[ℂ] G} {x : H →L[ℂ] H}
    (hj : ∀ f, s (J f) = J (r f)) (hc : ∀ f, x (C f) = C (r f))
    (hn : ∀ R X, test R X → ∃ R' X', test R' X' ∧ s * R = R' * s ∧ x * X = X' * x) :
    U ∘L s = x ∘L U := by
  apply hd.eq
  intro R X hx f
  obtain ⟨R',X',ht,hs,hh⟩ := hn R X hx
  change U (s (R (J f))) = x (U (R (J f)))
  rw [hu _ _ hx,← mul_apply_eq_comp x,hh,mul_apply_eq_comp,hc,← mul_apply_eq_comp s,
    hs,mul_apply_eq_comp,hj,hu _ _ ht]

end KiwiLean.R403.PairedTests
