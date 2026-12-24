import KiwiLean.R552.Matching

/-! # The free graph of a finite matching

Insertion of a legal edge removes exactly its endpoints from the free
vertices. We state the exact change to a local degree and preserve both
directions of the insertion/deletion bijection.
-/

set_option autoImplicit false
open Set Finset
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
variable {M : Finset (Sym2 V)} {u v w : V} {e : Sym2 V}

omit [Fintype V] in
@[simp] theorem covered_insert : covered (insert e M) = e.toFinset ∪ covered M := by
  ext x
  simp

@[simp] theorem free_insert : free (insert e M) = free M \ e.toFinset := by
  ext x
  simp only [free,covered_insert,Finset.mem_sdiff,Finset.mem_univ,Finset.mem_union,true_and,not_or]
  tauto

/-- An edge that may be inserted into the matching. -/
def Insertable (G : SimpleGraph V) (M : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∀ ⦃x : V⦄, x ∈ e → x ∈ free M

theorem insertable_mk : Insertable G M s(u,v) ↔
    G.Adj u v ∧ u ∈ free M ∧ v ∈ free M := by
  constructor
  · intro h
    exact ⟨h.1,h.2 (Sym2.mem_iff.mpr (Or.inl rfl)),h.2 (Sym2.mem_iff.mpr (Or.inr rfl))⟩
  · intro ⟨h,hu,hv⟩
    refine ⟨h,?_⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

theorem Insertable.notMem (h : Insertable G M e) : e ∉ M := by
  obtain ⟨x,hx⟩ := e.toFinset.nonempty_of_ne_empty (e.toFinset_ne_empty)
  have he := Sym2.mem_toFinset.mp hx
  exact fun hm => mem_free.mp (h.2 he) _ hm he

theorem Insertable.isMatching (he : Insertable G M e) (hM : IsMatching G M) :
    IsMatching G (insert e M) := by
  apply isMatching_insert hM he.1
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  exact (Finset.mem_sdiff.mp (he.2 (Sym2.mem_toFinset.mp hx))).2 hx'

theorem IsMatching.insertable_erase (hM : IsMatching G M) (he : e ∈ M) :
    Insertable G (M.erase e) e := by
  refine ⟨hM.1 _ he,?_⟩
  intro x hx
  apply mem_free.mpr
  intro f hf hxf
  obtain ⟨hne,hf⟩ := mem_erase.mp hf
  exact hM.2 hf he hne hxf hx

/-- Each matching with a marked edge comes from a smaller matching and
one legal insertion. -/
def markedEdgeEquiv (G : SimpleGraph V) (t : ℕ) :
    (Σ M : SizedMatching G (t+1), ↥M.1) ≃
      Σ M : SizedMatching G t, {e : Sym2 V // Insertable G M.1 e} where
  toFun p :=
    ⟨⟨p.1.1.erase p.2,(p.1.2.1.mono (erase_subset _ _)),by
      rw [Finset.card_erase_of_mem p.2.2,p.1.2.2,Nat.add_sub_cancel]⟩,
      ⟨p.2.1,p.1.2.1.insertable_erase p.2.2⟩⟩
  invFun p :=
    ⟨⟨insert p.2.1 p.1.1,p.2.2.isMatching p.1.2.1,by
      rw [Finset.card_insert_of_notMem p.2.2.notMem,p.1.2.2]⟩,
      ⟨p.2.1,mem_insert_self _ _⟩⟩
  left_inv p := by
    obtain ⟨M,e⟩ := p
    have hm := Finset.insert_erase e.2
    have ha : ∀ M N : SizedMatching G (t+1), M = N →
        ∀ x : (↑M.1 : Type _), ∀ y : (↑N.1 : Type _), x.1 = y.1 → HEq x y :=
      fun M N h => by subst N; exact fun _ _ he => heq_of_eq (Subtype.ext he)
    exact Sigma.ext (Subtype.ext hm) (ha _ _ (Subtype.ext hm) _ _ rfl)
  right_inv p := by
    obtain ⟨M,e⟩ := p
    have hm := Finset.erase_insert e.2.notMem
    have ha : ∀ M N : SizedMatching G t, M = N →
        ∀ x : {x : Sym2 V // Insertable G M.1 x}, ∀ y : {y : Sym2 V // Insertable G N.1 y},
          x.1 = y.1 → HEq x y :=
      fun M N h => by subst N; exact fun _ _ he => heq_of_eq (Subtype.ext he)
    exact Sigma.ext (Subtype.ext hm) (ha _ _ (Subtype.ext hm) _ _ rfl)

variable (G) [DecidableRel G.Adj]

def freeNeighbors (M : Finset (Sym2 V)) (u : V) : Finset V :=
  (free M).filter (G.Adj u)

def freeDegree (M : Finset (Sym2 V)) (u : V) : ℕ :=
  (freeNeighbors G M u).card

@[simp] theorem mem_freeNeighbors {x : V} :
    x ∈ freeNeighbors G M u ↔ x ∈ free M ∧ G.Adj u x := by
  simp [freeNeighbors]

@[simp] theorem freeDegree_empty : freeDegree G ∅ u = G.degree u := by
  rw [freeDegree,← G.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp [free]

theorem freeNeighbors_insert :
    freeNeighbors G (insert e M) u = freeNeighbors G M u \ e.toFinset := by
  ext x
  simp only [mem_freeNeighbors,free_insert,Finset.mem_sdiff]
  tauto

theorem freeNeighbors_card_add_covered (M : Finset (Sym2 V)) (u : V) :
    freeDegree G M u + ((covered M).filter (G.Adj u)).card = G.degree u := by
  rw [freeDegree,← G.card_neighborFinset_eq_degree]
  have h : ((covered M).filter (G.Adj u)) ⊆ G.neighborFinset u := by
    intro x hx
    exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hx).2
  rw [← Finset.card_sdiff_add_card_eq_card h]
  congr 2
  ext x
  simp only [mem_freeNeighbors,free,Finset.mem_sdiff,Finset.mem_univ,true_and,
    G.mem_neighborFinset,Finset.mem_filter]
  tauto

theorem freeDegree_le (M : Finset (Sym2 V)) (u : V) : freeDegree G M u ≤ G.degree u := by
  have := freeNeighbors_card_add_covered G M u
  omega

theorem freeDegree_insert_add (M : Finset (Sym2 V)) {e : Sym2 V}
    (h : Insertable G M e) (u : V) :
    freeDegree G (insert e M) u + (e.toFinset.filter (G.Adj u)).card = freeDegree G M u := by
  have hs : e.toFinset.filter (G.Adj u) ⊆ freeNeighbors G M u := by
    intro x hx
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
    exact (mem_freeNeighbors G).mpr ⟨h.2 (Sym2.mem_toFinset.mp hx),ha⟩
  simp only [freeDegree,freeNeighbors_insert]
  rw [← Finset.card_sdiff_add_card_eq_card hs]
  congr 2
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_filter,mem_freeNeighbors]
  tauto

lemma degree_two_insert (h : Insertable G M s(v,w)) :
    freeDegree G (insert s(v,w) M) u + (if G.Adj u v then 1 else 0) +
      (if G.Adj u w then 1 else 0) = freeDegree G M u := by
  have he : Sym2.toFinset s(v,w) = {v,w} := by
    ext x; simp [Sym2.mem_iff]
  have hvw := (insertable_mk.mp h).1.ne
  have hc : (({v,w} : Finset V).filter (G.Adj u)).card =
      (if G.Adj u v then 1 else 0) + (if G.Adj u w then 1 else 0) := by
    by_cases h₁ : G.Adj u v <;> by_cases h₂ : G.Adj u w <;> simp [Finset.filter_insert,Finset.filter_singleton,h₁,h₂,hvw]
  have ht := freeDegree_insert_add G M h u
  rw [he,hc] at ht
  omega

end KiwiLean.R552
