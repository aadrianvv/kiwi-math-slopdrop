module

public import KiwiLean.SpeyerP2aSupport.SpeyerP2aRelative

@[expose] public section

open Set Matroid
open scoped BigOperators
namespace KiwiLean.Speyer

/-- Loops of a graded block M|B/A are exactly the elements in B minus A
already spanned by A. This is the actual Mathlib minor, not a supplied
zero/one table. -/
theorem graded_block_loop_iff {E : Type*} (M : Matroid E) {A B : Set E}
    (hAB : A ⊆ B) (hB : B ⊆ M.E) (e : E) :
    ((M ↾ B) ／ A).IsLoop e ↔ e ∈ (M.closure A ∩ B) \ A := by
  rw [contract_isLoop_iff_mem_closure, M.restrict_closure_eq hAB hB]
  rfl

noncomputable def flagLoopCount {E : Type*} (M : Matroid E) :
    List (Set E) → ℕ
  | [] => 0
  | [_] => 0
  | A::B::xs => (((M ↾ B) ／ A).loops).ncard + flagLoopCount M (B::xs)

/-- The weight rule of FSS §3.4 on a cone of the proper dimension, with
endpoints already included in the corresponding flag. -/
noncomputable def thickFlagWeight {E : Type*} (M : Matroid E)
    (thickness : ℕ) (flag : List (Set E)) : ℕ :=
  if flagLoopCount M flag ≤ thickness then 1 else 0

/-- One transverse pair in a fan-displacement evaluation. The displacement
and lattice index are certified by the external toric formula. -/
structure FanDisplacementPair (E : Type*) where
  contractionFlag : List (Set E)
  dualDeletionFlag : List (Set E)
  latticeIndex : ℕ

noncomputable def fanPairMultiplicity {E : Type*} (D K : Matroid E)
    (v : FanDisplacementPair E) : ℕ :=
  thickFlagWeight K 0 v.contractionFlag *
    thickFlagWeight D✶ 2 v.dualDeletionFlag * v.latticeIndex

/-- External equality of two degree formulas, not an external sign
claim: toric localization evaluates the same degree as fan displacement
on Berg(K) and the Cremona pullback of Berg^2(D dual). -/
def FSSDisplacementDegree (E : Type*) : Prop :=
  ∀ (D K : Matroid E), 2 ≤ matroidRankNat D → matroidRankNat K + 1 = matroidRankNat D →
    ∀ (n : ℕ) (f : Fin (n+1) → E), Function.Injective f →
      Set.range f = D.E → Set.range f = K.E →
        ∀ (z : Fin (n+1) → ℝ), Function.Injective z →
          ∃ T : List (FanDisplacementPair E),
            (∑ s : FixedOrder (n+1), localMixed D K
              (List.ofFn (fun i => f (s i))) (fun i => z (s i)) (matroidRankNat D-2)) =
            ((T.map (fanPairMultiplicity D K)).sum : ℝ)

theorem fss_positive_from_displacement {E : Type*} (h : FSSDisplacementDegree E) :
    FSSPositivePair E := by
  intro D K hr hK n f hf hD hKground z hz
  obtain ⟨T, HT⟩ := h D K hr hK n f hf hD hKground z hz
  rw [HT]
  positivity

theorem speyer_p2a_quadratic_from_displacement {E : Type*} [Finite E]
    (g : Matroid E → Polynomial ℝ) (hDiag : FSSDiagonal g) (hDeg : FSSDisplacementDegree E)
    (hSP : SeriesParallelReduction g) (hComp : ComponentReduction g) (hChain : ConnectedMinorStep E) :
    (∀ M, 0 ≤ (g M).coeff 2) ∧
    (∀ N M : Matroid E, N ≤m M → CircuitConnected N → CircuitConnected M →
      2 ≤ N.E.ncard → (g N).coeff 2 ≤ (g M).coeff 2) :=
  speyer_p2a_quadratic_from_published_interfaces g hDiag
    (fss_positive_from_displacement hDeg) hSP hComp hChain

#print axioms graded_block_loop_iff
#print axioms speyer_p2a_quadratic_from_displacement
end KiwiLean.Speyer
