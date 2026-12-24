import KiwiLean.P6b.PairSweepTheorem

/-! Strictness of the pair-volume bound in the presence of disjoint edges. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem disjoint_strict_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j a b : V} (h : G.Adj i j) (hab : G.Adj a b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) :
    G.degree i+G.degree j < G.edgeFinset.card+1 := by
  classical
  let A := G.incidenceFinset i
  let B := G.incidenceFinset j
  have hc : A ∩ B ⊆ {s(i,j)} := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      have H := mem_inter.mp he
      have hi : i ∈ s(a,b) := (G.mem_incidenceFinset.mp H.1).2
      have hj : j ∈ s(a,b) := (G.mem_incidenceFinset.mp H.2).2
      rw [Sym2.mem_iff] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact False.elim (h.ne rfl)
      · exact mem_singleton_self _
      · exact mem_singleton.mpr Sym2.eq_swap
      · exact False.elim (h.ne rfl)
  have he : A ∪ B ⊂ G.edgeFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨union_subset (G.incidenceFinset_subset i)
      (G.incidenceFinset_subset j),fun he ↦ ?_⟩
    have hh : s(a,b) ∈ A ∪ B := by rw [he]; exact G.mem_edgeFinset.mpr hab
    rcases mem_union.mp hh with hm|hm
    · have h' := (G.mem_incidenceFinset.mp hm).2
      simp only [Sym2.mem_iff] at h'
      exact h'.elim (hai ∘ Eq.symm) (hbi ∘ Eq.symm)
    · have h' := (G.mem_incidenceFinset.mp hm).2
      simp only [Sym2.mem_iff] at h'
      exact h'.elim (haj ∘ Eq.symm) (hbj ∘ Eq.symm)
  have hs : (A ∩ B).card ≤ 1 := (card_le_card hc).trans_eq (card_singleton _)
  have hlt := card_lt_card he
  have hw := card_union_add_card_inter A B
  rw [show A.card = G.degree i from G.card_incidenceFinset_eq_degree i,
    show B.card = G.degree j from G.card_incidenceFinset_eq_degree j] at hw
  omega

theorem pair_charge_strict (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : ∀ i, 0 < G.degree i) {a b : V} (hab : G.Adj a b)
    (hbad : G.degree a+G.degree b < G.edgeFinset.card+1) :
    (∑ i, (1:ℝ)/((G.edgeFinset.card:ℝ)+1-G.degree i)) <
      (2*(Fintype.card V:ℝ))/((G.edgeFinset.card:ℝ)+1) := by
  classical
  let H : ℝ := G.edgeFinset.card + 1
  let d (i : V) : ℝ := G.degree i
  have hH : 0 < H := by unfold H; positivity
  have hd (i : V) : 0 < d i := by unfold d; exact_mod_cast hpos i
  have hden (i : V) : 0 < H-d i := by
    have hh : d i ≤ (G.edgeFinset.card:ℝ) := by unfold d; exact_mod_cast G.degree_le_card_edgeFinset i
    dsimp [H]
    linarith
  have hcomp (i j : V) :
      (if G.Adj i j then (H-d i)⁻¹ else 0) ≤ (if G.Adj i j then (d j)⁻¹ else 0) := by
    by_cases h : G.Adj i j
    · rw [ite_eq_left h,ite_eq_left h]
      have hp : d i + d j ≤ H := by
        dsimp [d,H]
        exact_mod_cast degree_pair_le_edges G h
      exact inv_anti₀ (hd j) (by linarith)
    · simp [h]
  have hstrict :
      (if G.Adj a b then (H-d a)⁻¹ else 0) < (if G.Adj a b then (d b)⁻¹ else 0) := by
    rw [ite_eq_left hab,ite_eq_left hab]
    have hb' : d a+d b < H := by dsimp [d,H]; exact_mod_cast hbad
    exact inv_strictAnti₀ (hd b) (by linarith)
  have hsum : (∑ i, d i / (H-d i)) < Fintype.card V := by
    calc
      _ = ∑ i, ∑ j, if G.Adj i j then (H-d i)⁻¹ else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
        simp only [d,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
      _ < ∑ i : V, ∑ j : V, if G.Adj i j then (d j)⁻¹ else 0 := by
        refine sum_lt_sum (fun i _ ↦ sum_le_sum (fun j _ ↦ hcomp i j)) ⟨a,mem_univ _,?_⟩
        exact sum_lt_sum (fun j _ ↦ hcomp a j) ⟨b,mem_univ _,hstrict⟩
      _ = ∑ j : V, ∑ i : V, if G.Adj j i then (d j)⁻¹ else 0 := by
        rw [sum_comm]
        simp only [G.adj_comm]
      _ = _ := by
        have hconst (j : V) :
            (∑ i : V, if G.Adj j i then (d j)⁻¹ else 0) = 1 := by
          rw [← sum_filter,sum_const,nsmul_eq_mul]
          rw [← SimpleGraph.neighborFinset_eq_filter, ← SimpleGraph.degree]
          change d j * (d j)⁻¹ = 1
          exact mul_inv_cancel₀ (hd j).ne'
        simp only [hconst,sum_const,card_univ,nsmul_eq_mul,mul_one]
  change (∑ i, 1/(H-d i)) < 2*(Fintype.card V:ℝ)/H
  rw [lt_div_iff₀ hH, Finset.sum_mul]
  have He (i : V) : 1/(H-d i)*H = 1+d i/(H-d i) := by
    field_simp [(hden i).ne']
    ring
  simp only [He,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith only [hsum]

/-- Strictness when there are two disjoint edges and all vertices are in the support. -/
theorem pairVolume_strict_on_support (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ i, ∃ j, G.Adj i j)
    {i j a b : V} (h : G.Adj i j) (hab : G.Adj a b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) :
    pairVolume G < 1 / ((G.edgeFinset.card:ℝ)+1) := by
  classical
  have hn : 0 < (2:ℝ)*Fintype.card V := by
    have := Fintype.card_pos (α := V) (h := ⟨i⟩)
    positivity
  have H (v : V) : pairVolume (dropVertex G v) ≤
      1 / ((G.edgeFinset.card:ℝ)+1-G.degree v) := by
    have hh := pairVolume_bound (dropVertex G v)
    have hu : (dropVertex G v).edgeFinset.card = G.edgeFinset.card-G.degree v :=
      (G.card_edgeFinset_induce_compl_singleton v).trans (G.card_edgeFinset_deleteIncidenceSet v)
    rw [hu,Nat.cast_sub (G.degree_le_card_edgeFinset v),sub_add_eq_add_sub] at hh
    exact hh
  refine ((pairVolume_deletion G ⟨i⟩ hG).trans
    (div_le_div_of_nonneg_right (sum_le_sum (fun x _ ↦ H x)) hn.le)).trans_lt ?_
  apply (div_lt_iff₀ hn).mpr
  rw [div_mul_eq_mul_div,one_mul]
  exact pair_charge_strict G (fun x ↦ (G.degree_pos_iff_exists_adj x).mpr (hG x)) h
    (disjoint_strict_degree G h hab hai haj hbi hbj)

/-- Isolated coordinates cannot rescue equality. -/
theorem pairVolume_strict (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j a b : V} (h : G.Adj i j) (hab : G.Adj a b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) :
    pairVolume G < 1 / ((G.edgeFinset.card:ℝ)+1) := by
  classical
  suffices H : ∀ n : ℕ, ∀ (T : Type) [Fintype T] [DecidableEq T] (K : SimpleGraph T)
      [DecidableRel K.Adj], Fintype.card T = n →
      ∀ i j a b, K.Adj i j → K.Adj a b → a ≠ i → a ≠ j → b ≠ i → b ≠ j →
        pairVolume K < 1 / ((K.edgeFinset.card:ℝ)+1) by
    exact H _ V G rfl i j a b h hab hai haj hbi hbj
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ _ K _ hn i j a b hij hab hai haj hbi hbj
    by_cases hK : ∀ v, ∃ w, K.Adj v w
    · exact pairVolume_strict_on_support K hK hij hab hai haj hbi hbj
    · push Not at hK
      obtain ⟨v,hv⟩ := hK
      have hl (x y : T) (hxy : K.Adj x y) : x ≠ v := fun e ↦ hv y (e ▸ hxy)
      let ii : Remaining v := ⟨i,hl i j hij⟩
      let jj : Remaining v := ⟨j,hl j i hij.symm⟩
      let aa : Remaining v := ⟨a,hl a b hab⟩
      let bb : Remaining v := ⟨b,hl b a hab.symm⟩
      have hn' : Fintype.card (Remaining v) < n := by
        have h0 := Fintype.card_pos (α := T) (h := ⟨v⟩)
        unfold Remaining
        rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,hn]
        omega
      have hD : (dropVertex K v).edgeFinset.card = K.edgeFinset.card - K.degree v :=
        (K.card_edgeFinset_induce_compl_singleton v).trans (K.card_edgeFinset_deleteIncidenceSet v)
      have hd : K.degree v = 0 := (K.degree_eq_zero v).mpr hv
      have H := ih _ hn' (Remaining v) (dropVertex K v) rfl ii jj aa bb hij hab
        (fun e ↦ hai (congrArg Subtype.val e)) (fun e ↦ haj (congrArg Subtype.val e))
        (fun e ↦ hbi (congrArg Subtype.val e)) (fun e ↦ hbj (congrArg Subtype.val e))
      rw [pairVolume_isolate K v hv]
      simpa only [hD,hd,Nat.sub_zero] using H

#print axioms pairVolume_strict
#print axioms pairVolume_strict_on_support
#print axioms pair_charge_strict
end
end KiwiLean.P6b
