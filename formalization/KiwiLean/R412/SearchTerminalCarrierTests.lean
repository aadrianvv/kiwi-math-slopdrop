import KiwiLean.R412.SearchTerminalCarrierBins

/-! The ordinal list of every form times every dyadic test level must
retain both multiplicities and exact widths. This reindexes only the
test carrier; no tests are removed, combined, or added. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.Perturbation.Exact.Carrier
variable {X E A A' : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [Fintype A] [Fintype A'] (a : A≃A')
variable {l M k : ℕ}

def tests (Z : Bins X E A) : Bins X E A' :=
  ⟨Z.names∘a.symm,Z.width∘a.symm,Z.S,Z.aux,Z.d,Z.w∘a.symm,Z.C,Z.B,Z.limit⟩

theorem tests_permit (Z : Bins X E A) (l M k : ℕ) :
    (tests a Z).permit l M k=Z.permit l M k := by
  apply Bool.eq_iff_iff.mpr
  rw [Bins.permit,Bins.permit,decide_eq_true_iff,decide_eq_true_iff]
  simp only [tests,Function.comp_def]
  constructor
  · rintro ⟨H,K,L,Htests⟩
    refine ⟨H,K,L,fun x=>?_⟩
    let P (x : A) := 1≤Z.width x ∧ (∀ f,0≤((Z.names x).cuts Z.S).cost f) ∧
      (∀ u,0≤Z.w x u ∧ Z.w x u≤Z.B) ∧
      (∀ u v,Z.d u v≤24*(↑M*Z.C)*↑k*Z.width x) ∧ verifyBalls Z.d (Z.w x) (Z.width x) Z.B=true
    exact (a.symm_apply_apply x) ▸ (show P (a.symm (a x)) from Htests (a x))
  · rintro ⟨H,K,L,Htests⟩
    exact ⟨H,K,L,fun x=>Htests (a.symm x)⟩

theorem tests_crowded (Z : Bins X E A) (c : Paint X l M) (σ : Slots X E l M→Fin k) :
    (tests a Z).crowded c σ=Z.crowded c σ := by
  apply Bool.eq_iff_iff.mpr
  rw [Bins.crowded,Bins.crowded,Perturbation.Exact.over,Perturbation.Exact.over,decide_eq_true_iff,decide_eq_true_iff]
  simp only [tests,Function.comp_def]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨a.symm x,y,h⟩
  · rintro ⟨x,y,h⟩
    refine ⟨a x,y,?_⟩
    simpa [Bins.share,tests,Function.comp_def] using h

#print axioms tests_permit
#print axioms tests_crowded
end KiwiLean.R412.Perturbation.Exact.Carrier
