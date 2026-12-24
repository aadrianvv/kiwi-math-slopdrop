import KiwiLean.P6b.ExactStrictOrder
import KiwiLean.P6b.ExactCap

/-! A cover can be deleted without changing any other comparison,
and a nontotal order can gain just one comparison. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [P : PartialOrder V]

private def arcs (Q : PartialOrder V) := univ.filter (fun z : V × V ↦ Q.lt z.1 z.2)

omit [DecidableEq V] in
private theorem addable {u v : V} (hu : ¬u ≤ v) (hv : ¬v ≤ u) :
    ∃ x y : V, (¬x ≤ y) ∧ (¬y ≤ x) ∧ (∀ z, z < x → z < y) ∧
      ∀ z, y < z → x < z := by
  obtain ⟨x,hx,hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun x : V ↦ ∃ y, (¬x ≤ y) ∧ ¬y ≤ x) ⟨u,v,hu,hv⟩
  obtain ⟨y,⟨hxy,hyx⟩,hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun y : V ↦ (¬x ≤ y) ∧ ¬y ≤ x) hx
  refine ⟨x,y,hxy,hyx,?_,?_⟩
  · intro z hz
    have hh : ¬ y ≤ z := fun he ↦ hyx (he.trans hz.le)
    exact lt_of_le_not_ge (by
      by_contra hb
      exact hz.not_ge (hmin ⟨y,hb,hh⟩ hz.le)) hh
  · intro z hz
    have hh : ¬ z ≤ x := fun he ↦ hyx (hz.le.trans he)
    exact lt_of_le_not_ge (by
      by_contra hb
      exact hz.not_ge (hmax ⟨hb,hh⟩ hz.le)) hh

omit [DecidableEq V] in
private theorem incomparable_pair [Nonempty V] (hc : comparisons V < (Fintype.card V).choose 2) :
    ∃ u v : V, (¬u ≤ v) ∧ ¬v ≤ u := by
  have hh := incomparability_edges V
  have hp (a : ℕ) (ha : a + comparisons V = (Fintype.card V).choose 2) : 0 < a := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (hp _ hh)
  induction z using Sym2.ind with
  | h u v =>
    obtain ⟨hne,hinc⟩ := (SimpleGraph.compl_adj _ _ _).mp (SimpleGraph.mem_edgeFinset.mp hz)
    exact ⟨u,v,fun h ↦ hinc (.inl (lt_of_le_of_ne h hne)),
      fun h ↦ hinc (.inr (lt_of_le_of_ne h hne.symm))⟩

theorem add_comparison [Nonempty V] (hc : comparisons V < (Fintype.card V).choose 2) :
    ∃ e, Realizes (Fintype.card V) (comparisons V + 1) e ∧ e < extensions V := by
  obtain ⟨u,v,hu,hv⟩ := incomparable_pair hc
  obtain ⟨x,y,hxy,hyx,hleft,hright⟩ := addable hu hv
  let r (a b : V) := a < b ∨ (a = x ∧ b = y)
  let : IsStrictOrder V r :=
    { irrefl := by
        rintro a (ha|⟨ha,hb⟩)
        · exact lt_irrefl _ ha
        · exact hxy (ha.symm.trans hb).le
      trans := by
        rintro a b c (ha|⟨ha,hb⟩) (hd|⟨he,hf⟩)
        · exact .inl (ha.trans hd)
        · exact .inl (hf.symm ▸ hleft a (he ▸ ha))
        · exact .inl (ha.symm ▸ hright c (hb ▸ hd))
        · exact (hyx (hb.symm.trans he).le).elim }
  have hnot : (x,y) ∉ arcs P := fun h ↦ hxy (mem_filter.mp h).2.le
  let Q := partialOrderOfSO r
  have heq : arcs Q = insert (x,y) (arcs P) := by
    ext ⟨a,b⟩
    simp only [arcs,mem_filter,mem_univ,true_and,mem_insert,Prod.mk.injEq]
    exact or_comm
  have hcard : @comparisons V _ Q = @comparisons V _ P + 1 := by
    change (arcs Q).card = (arcs P).card + 1
    rw [heq,card_insert_of_notMem hnot]
  exact ⟨_,⟨V,inferInstance,inferInstance,Q,rfl,hcard,rfl⟩,extensions_strict (P := P) Q
    (fun _ _ h ↦ .inl h) hxy (.inr ⟨rfl,rfl⟩)⟩

theorem remove_comparison (hc : 0 < comparisons V) :
    ∃ e, Realizes (Fintype.card V) (comparisons V - 1) e ∧ extensions V < e := by
  obtain ⟨⟨x,z⟩,hz⟩ := card_pos.mp (show 0 < (arcs P).card from hc)
  obtain ⟨y,hxy,hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun y : V ↦ x < y) ⟨z,(mem_filter.mp hz).2⟩
  let r (a b : V) := a < b ∧ (a,b) ≠ (x,y)
  let : IsStrictOrder V r :=
    { irrefl := fun _ h ↦ lt_irrefl _ h.1
      trans := by
        rintro a b c hab hbc
        refine ⟨hab.1.trans hbc.1,?_⟩
        intro he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact hbc.1.not_ge (hmin hab.1 hbc.1.le) }
  have hne : x ≠ y := hxy.ne
  let Q := partialOrderOfSO r
  have heq : arcs Q = (arcs P).erase (x,y) := by
    ext ⟨a,b⟩
    simp only [arcs,mem_filter,mem_univ,true_and,mem_erase]
    exact and_comm
  have hmem : (x,y) ∈ arcs P := mem_filter.mpr ⟨mem_univ _,hxy⟩
  have hcard : @comparisons V _ Q = @comparisons V _ P - 1 := by
    change (arcs Q).card = (arcs P).card - 1
    rw [heq,card_erase_of_mem hmem]
  have hnot : ¬Q.le x y := by
    rintro (he|he)
    · exact hne he
    · exact he.2 rfl
  exact ⟨_,⟨V,inferInstance,inferInstance,Q,rfl,hcard,rfl⟩,@extensions_strict V _ _ Q P
    (fun _ _ h ↦ h.1) x y hnot hxy⟩

#print axioms add_comparison
#print axioms remove_comparison
end
end KiwiLean.P6b.Exact
