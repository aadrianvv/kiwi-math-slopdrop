import KiwiLean.S0047.FiniteDonorReach
import KiwiLean.S0047.FiniteOffPrefix

/-! A checked donor route can replace a spectral character test.
Only earlier degrees no larger than the chosen bound are needed. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset

def routeCheck (W : List (List ℕ)) (pick : List ℕ → ℕ)
    (check : List ℕ → Bool) (v : List ℕ) : Bool :=
  match W[pick v]? with
  | none => check v
  | some w => decide (patternFits w v)

theorem narrow_of_routed {i : Fin 55} {N g : ℕ} (s : Fin 49)
    (index : stripIndex s = i) (gap : stripGap s = g) (active : 13 ≤ i.val) (used : Active i)
    (sixth : ∀ {μ : YoungDiagram}, Tableau (i.val+10) μ → μ.colLen 0 = 6 →
      μ.rowLen 0 < max 2 (μ.rowLen 1)+g → Both (finiteSource i) μ)
    (W : List (List ℕ)) (pick : List ℕ → ℕ) (k : ℕ)
    (known : ∀ j : Fin 55, 5 ≤ j.val → j.val ≤ k → Solved j)
    (ready : ∀ w ∈ W, Reach i w)
    (size : ∀ w ∈ W, i.val ≤ k+w.sum)
    (hN : i.val+10 ≤ N) (F : RowEvaluator) (hF : RowEvaluatorCorrect N F)
    (X : Multiset ℕ → ℤ) (U : Bool → ℤ) (order : List (Multiset ℕ)) (limit : List ℕ → ℕ)
    (hX : ∀ u ∈ quickClassCatalogue (i.val+10), X u =
      F (finiteSource i).rowLens (quickFullRows (i.val+10) u))
    (hU : ∀ p, energy (quickClassCatalogue (i.val+10)) (classSize (i.val+10)) (twiceSignedRow p X) = U p)
    (ho : ∀ u ∈ order, u ∈ quickClassCatalogue (i.val+10))
    (hk : (quickPartitionRows (i.val+10) (i.val+10)).all
      (sixOffCheck (i.val+10) g (routeCheck W pick (shortPairCheck (i.val+10) F X U order limit))) = true) :
    Narrow i g := by
  intro a μ t hreq height thin
  by_cases three : μ.colLen 0 = 3
  · subst i g
    have H := triple_complete s active t three thin
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  by_cases four : μ.colLen 0 = 4
  · subst i g
    have H := four_boundary s used active t four thin
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  by_cases five : μ.colLen 0 = 5
  · subst i g
    have H := five_boundary s used active t five thin
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  by_cases sixRows : μ.colLen 0 = 6
  · have H := sixth t sixRows thin
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  by_cases hook : i.val+7 ≤ μ.colLen 0
  · have H := finite_third_tall active t hreq hook
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  let n := i.val+10
  have hμ : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have hr := List.all_eq_true.mp hk μ.rowLens (by rw [quickPartitionRows_eq,←hμ];exact rowLens_in_partitionRows μ)
  rw [sixOffCheck,length_rowLens,readRow_rowLens,readRow_rowLens,ite_eq_right (by omega)] at hr
  unfold routeCheck at hr
  by_cases notFound : W[pick μ.rowLens]? = none
  case neg =>
    obtain ⟨w,E⟩ := Option.ne_none_iff_exists'.mp notFound
    have hit := List.mem_of_getElem? E
    rw [E] at hr
    have H := routed_of_base (fun j lo _ hi _ => known j lo hi) t (ready w hit) (size w hit)
      (pattern_removable (of_decide_eq_true hr))
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  rw [notFound] at hr
  have hb : rowNeedsBoth μ.rowLens = true := by simpa only [rowNeedsBoth,length_rowLens,
    readRow_rowLens,decide_eq_true_eq,ExteriorRequired] using hreq
  simp only [shortPairCheck,hb,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hr
  let Y := shortTarget n F μ.rowLens
  let cut := prefixAt order (limit μ.rowLens)
  have hh (p : Bool) (hc : prefixGood n X Y U cut p = true) : 0 < signedMultiplicity a t p := by
    have H := of_decide_eq_true hc
    apply signedMultiplicity_pos_of_class_certificate a t p X Y _ _ cut _ H.1
    · simpa only [←quickClassCatalogue_eq,hU] using H.2
    · intro g
      rw [hX _ (by rw [quickClassCatalogue_eq]; exact cycleType_mem g),quickFullRows_eq,fullCycleRows_perm]
      exact hF.genuine hN a g
    · intro g
      exact shortTarget_genuine t hN F hF g
    · intro u hu
      rw [←quickClassCatalogue_eq]
      exact ho u (List.mem_of_mem_take (List.mem_toFinset.mp hu))
  exact ⟨hh true hr.1,hh false hr.2⟩

#print axioms narrow_of_routed
end
end KiwiLean.S0047.FiniteCore
