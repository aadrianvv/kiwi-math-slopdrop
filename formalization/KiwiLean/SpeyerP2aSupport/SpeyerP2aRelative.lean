module

public import KiwiLean.SpeyerP2aSupport.SpeyerActualMinorData

@[expose] public section

open Set Matroid Polynomial
open scoped BigOperators
namespace KiwiLean.Speyer

/-- External interface for the diagonal evaluation of the actual Speyer
polynomial: Fink–Shaw–Speyer 3.8, with ordinary toric localization and
the usual rank support. This does not assume any mixed minor identity. -/
def FSSDiagonal {E : Type*} (g : Matroid E → ℝ[X]) : Prop :=
  ∀ (M : Matroid E), CircuitConnected M →
    ∀ (n : ℕ), 0 < n → ∀ (f : Fin (n+1) → E), Function.Injective f → Set.range f = M.E →
      ∀ (z : Fin (n+1) → ℝ), Function.Injective z →
        (g M).coeff 2 = if matroidRankNat M < 2 then 0 else
          ∑ s : FixedOrder (n+1), localQuadratic M
            (List.ofFn (fun i => f (s i))) (fun i => z (s i)) (matroidRankNat M-2)

/-- External interface for Fink–Shaw–Speyer 3.6 and 2.12 and ordinary
toric localization. The two matroids here can be arbitrary on the same
ground, of ranks r and r-1. The input is nonnegativity of the degree
of the product of two effective cycles, not positivity of g. -/
def FSSPositivePair (E : Type*) : Prop :=
  ∀ (D K : Matroid E), 2 ≤ matroidRankNat D → matroidRankNat K + 1 = matroidRankNat D →
    ∀ (n : ℕ) (f : Fin (n+1) → E), Function.Injective f →
      Set.range f = D.E → Set.range f = K.E →
        ∀ (z : Fin (n+1) → ℝ), Function.Injective z →
          0 ≤ ∑ s : FixedOrder (n+1), localMixed D K
            (List.ofFn (fun i => f (s i))) (fun i => z (s i)) (matroidRankNat D-2)

theorem localLowerQuadratic_eq {E : Type*} {n : ℕ} (M : Matroid E)
    (L : List E) (x : Fin (n+1) → ℝ) (d : ℕ) :
    localLowerQuadratic M L x d =
      if d = 0 then 0 else localQuadratic M L x (d-1) := by
  unfold localLowerQuadratic lowerQuadraticNumerator previousCoeff localQuadratic quadraticNumerator
  split <;> simp_all

/-- New connected/connected step from the published diagonal and
independent effectivity interfaces. All insertion/deletion/contraction
bookkeeping and the global change of permutation index are checked. -/
theorem connected_mixed_quadratic_of_FSS {E : Type*} [Finite E]
    (g : Matroid E → ℝ[X]) (hDiag : FSSDiagonal g) (hEff : FSSPositivePair E)
    (M : Matroid E) {e : E}
    (hM : CircuitConnected M) (hsize : 2 < M.E.ncard) (he : e ∈ M.E)
    (hD : CircuitConnected (M ＼ {e})) (hK : CircuitConnected (M ／ {e})) :
    (g (M ＼ {e})).coeff 2 + (g (M ／ {e})).coeff 2 ≤ (g M).coeff 2 := by
  classical
  let D := M ＼ {e}
  let K := M ／ {e}
  obtain ⟨hl,hc⟩ := connected_nonloop_and_noncoloop M hM (by omega) he
  have hnC := connected_no_coloops M hM (by omega)
  have hDE : D.E = M.E \ {e} := Matroid.delete_ground M {e}
  have hKE : K.E = M.E \ {e} := Matroid.contract_ground M {e}
  have hDsz : 1 < D.E.ncard := by
    rw [hDE,Set.ncard_sdiff_singleton_of_mem he]
    omega
  have hDC := connected_no_coloops D hD hDsz
  obtain ⟨hRD,hRK⟩ := true_minor_ranks M hl hc
  change matroidRankNat D = matroidRankNat M at hRD
  change matroidRankNat K + 1 = matroidRankNat M at hRK
  let n := M.E.ncard-2
  have hn : M.E.ncard = n+2 := by dsimp [n]; omega
  have hn' : 0 < n := by omega
  obtain ⟨f,hfi,hf,hf0⟩ := enumerate_ground_from_mark M he n hn
  let f' (i : Fin (n+1)) := f i.succ
  have hf'i : Function.Injective f' := hfi.comp (Fin.succ_injective _)
  have hf'D : Set.range f' = D.E := by
    have H := old_traversal_range f hfi (Equiv.refl (Fin (n+1)))
    simpa [f',hf,hf0,hDE] using H
  have hf'K : Set.range f' = K.E := hf'D.trans (hDE.trans hKE.symm)
  let z (i : Fin (n+2)) : ℝ := i.val
  have hzi : Function.Injective z := fun a b h => Fin.ext (by change (a.val : ℝ) = (b.val : ℝ) at h; exact_mod_cast h)
  let z' (i : Fin (n+1)) := z i.succ
  have hz'i : Function.Injective z' := hzi.comp (Fin.succ_injective _)
  have GM := hDiag M hM (n+1) (by omega) f hfi hf z hzi
  have GD := hDiag D hD n hn' f' hf'i hf'D z' hz'i
  have GK := hDiag K hK n hn' f' hf'i hf'K z' hz'i
  let r := matroidRankNat M
  by_cases hr : r < 2
  · have hrd : matroidRankNat D < 2 := by omega
    have hrk : matroidRankNat K < 2 := by omega
    change matroidRankNat M < 2 at hr
    rw [ite_eq_left hr] at GM
    rw [ite_eq_left hrd] at GD
    rw [ite_eq_left hrk] at GK
    change (g D).coeff 2+(g K).coeff 2 ≤ (g M).coeff 2
    rw [GM,GD,GK]
    norm_num
  have hr' : ¬ matroidRankNat M < 2 := hr
  have hrd : ¬ matroidRankNat D < 2 := by omega
  rw [ite_eq_right hr'] at GM
  rw [ite_eq_right hrd,hRD] at GD
  have GK' : (g K).coeff 2 = ∑ s : FixedOrder (n+1), localLowerQuadratic K
      (List.ofFn (fun i => f' (s i))) (fun i => z' (s i)) (matroidRankNat M-2) := by
    simp_rw [localLowerQuadratic_eq]
    by_cases h : matroidRankNat K < 2
    · have hzero : matroidRankNat M - 2 = 0 := by omega
      simp [GK,h,hzero]
    · have hne : matroidRankNat M - 2 ≠ 0 := by omega
      have hh : matroidRankNat M - 2 - 1 = matroidRankNat K - 2 := by omega
      simpa only [ite_eq_right hne,hh,ite_eq_right h] using GK
  have H := actual_global_quadratic_difference M n f hfi hf hf0 hl hnC hDC z hzi
    (matroidRankNat M-2)
  change _ - (∑ s : FixedOrder (n+1), localQuadratic D
      (List.ofFn (fun i => f' (s i))) (fun i => z' (s i)) (matroidRankNat M-2)) -
      (∑ s : FixedOrder (n+1), localLowerQuadratic K
      (List.ofFn (fun i => f' (s i))) (fun i => z' (s i)) (matroidRankNat M-2)) =
      (∑ s : FixedOrder (n+1), localMixed D K
      (List.ofFn (fun i => f' (s i))) (fun i => z' (s i)) (matroidRankNat M-2)) at H
  rw [← GM,← GD,← GK'] at H
  have HE := hEff D K (by omega) (hRK.trans hRD.symm) n f' hf'i hf'D hf'K z' hz'i
  rw [hRD,← H] at HE
  exact le_of_sub_nonneg (by linarith : 0 ≤ (g M).coeff 2 - ((g D).coeff 2+(g K).coeff 2))


section Global

variable {E : Type*} [Finite E]

/-- Published series/parallel plus 2-sum formulas for the case in which
one minor disconnects. Neither inequality nor sign is an input. -/
def SeriesParallelReduction (g : Matroid E → ℝ[X]) : Prop :=
  ∀ (M : Matroid E), CircuitConnected M → 2 < M.E.ncard → ∀ e ∈ M.E,
    let D := M ＼ {e}
    let K := M ／ {e}
    (¬ CircuitConnected D → CircuitConnected K ∧ g M = g K) ∧
    (¬ CircuitConnected K → CircuitConnected D ∧ g M = g D)

/-- Degree at most one on ground sets of size at most two, and
the published direct-sum/component and beta-coefficient formulas. -/
def ComponentReduction (g : Matroid E → ℝ[X]) : Prop :=
  (∀ M, M.E.ncard ≤ 2 → (g M).coeff 2 = 0) ∧
  ∀ M, ¬ CircuitConnected M → g M = 0 ∨
    ∃ Ms : List (Matroid E), (∀ N ∈ Ms, CircuitConnected N) ∧
      (∀ N ∈ Ms, (g N).coeff 0 = 0 ∧ 0 ≤ (g N).coeff 1) ∧
      g M = (Ms.map g).prod

/-- Brylawski–Seymour connectivity-preserving minor step. -/
def ConnectedMinorStep (E : Type*) : Prop :=
  ∀ (N M : Matroid E), N ≤m M → N ≠ M →
    CircuitConnected N → CircuitConnected M → 2 ≤ N.E.ncard →
    ∃ e ∈ M.E,
      (let D := M ＼ {e}; CircuitConnected D ∧ N ≤m D) ∨
      (let K := M ／ {e}; CircuitConnected K ∧ N ≤m K)

theorem connected_sign_from_published_interfaces
    (g : Matroid E → ℝ[X]) (hDiag : FSSDiagonal g) (hEff : FSSPositivePair E)
    (hSP : SeriesParallelReduction g) (hComp : ComponentReduction g) :
    ∀ M, CircuitConnected M → 0 ≤ (g M).coeff 2 := by
  apply connected_quadratic_induction g
  · intro M h
    rw [hComp.1 M h]
  · intro M hM hsz e he
    have H := hSP M hM hsz e he
    let D := M ＼ {e}
    let K := M ／ {e}
    change (CircuitConnected D ∧ CircuitConnected K ∧
      (g D).coeff 2+(g K).coeff 2 ≤ (g M).coeff 2) ∨
      (CircuitConnected D ∧ (g M).coeff 2 = (g D).coeff 2) ∨
      (CircuitConnected K ∧ (g M).coeff 2 = (g K).coeff 2)
    by_cases hD : CircuitConnected D
    · by_cases hK : CircuitConnected K
      · exact .inl ⟨hD,hK,connected_mixed_quadratic_of_FSS g hDiag hEff M hM hsz he hD hK⟩
      · exact .inr (.inl ⟨(H.2 hK).1,congrArg (fun p : ℝ[X] => p.coeff 2) (H.2 hK).2⟩)
    · exact .inr (.inr ⟨(H.1 hD).1,congrArg (fun p : ℝ[X] => p.coeff 2) (H.1 hD).2⟩)

/-- Full quadratic Speyer conclusion relative to the named published
interfaces. The scope is finite matroids, not only representable ones. -/
theorem speyer_p2a_quadratic_from_published_interfaces
    (g : Matroid E → ℝ[X]) (hDiag : FSSDiagonal g) (hEff : FSSPositivePair E)
    (hSP : SeriesParallelReduction g) (hComp : ComponentReduction g) (hChain : ConnectedMinorStep E) :
    (∀ M, 0 ≤ (g M).coeff 2) ∧
    (∀ N M : Matroid E, N ≤m M → CircuitConnected N → CircuitConnected M →
      2 ≤ N.E.ncard → (g N).coeff 2 ≤ (g M).coeff 2) := by
  have H := connected_sign_from_published_interfaces g hDiag hEff hSP hComp
  refine ⟨arbitrary_quadratic_from_components g H hComp.2,?_⟩
  apply connected_minor_quadratic_monotone g
  intro N M hNM hne hN hM hsz
  obtain ⟨e,he,hcase⟩ := hChain N M hNM hne hN hM hsz
  refine ⟨e,he,?_⟩
  have hn : 2 < M.E.ncard := by
    have hlt : N.E.ncard < M.E.ncard := by
      exact Set.ncard_lt_ncard (hNM.subset.ssubset_of_ne (fun h => hne (hNM.eq_of_ground_subset h.symm.subset).symm))
    omega
  let D := M ＼ {e}
  let K := M ／ {e}
  have T := hSP M hM hn e he
  rcases hcase with ⟨hD,hND⟩ | ⟨hK,hNK⟩
  · left
    refine ⟨hD,hND,?_⟩
    by_cases hK : CircuitConnected K
    · have hG := connected_mixed_quadratic_of_FSS g hDiag hEff M hM hn he hD hK
      have hK0 := H K hK
      linarith
    · rw [(T.2 hK).2]
  · right
    refine ⟨hK,hNK,?_⟩
    by_cases hD : CircuitConnected D
    · have hG := connected_mixed_quadratic_of_FSS g hDiag hEff M hM hn he hD hK
      have hD0 := H D hD
      linarith
    · rw [(T.1 hD).2]

#print axioms connected_mixed_quadratic_of_FSS
#print axioms speyer_p2a_quadratic_from_published_interfaces
end Global
end KiwiLean.Speyer
