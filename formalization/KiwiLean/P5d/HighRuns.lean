import KiwiLean.P5d.CellBlocks

/-! A fixed-gap decomposition. Only endpoints of runs have to be
specified, not the set of occupied cells. A run too wide to fit in
one short comparison window already forces many disjoint jumps. -/
namespace KiwiLean.P5d.High
open Finset
noncomputable section

abbrev Span := ℕ × ℕ
def apart (p q : Span) := p.2 ≤ q.1 ∨ q.2 ≤ p.1

structure Jumps (L : ℕ) (s : Finset ℕ) (g : Finset Span) : Prop where
  ends : ∀ p ∈ g, p.1 ∈ s ∧ p.2 ∈ s
  large : ∀ p ∈ g, p.1+L < p.2
  separate : ∀ p ∈ g, ∀ q ∈ g, p ≠ q → apart p q

def heads (L : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun i ↦ ∀ j ∈ s, j < i → j+L < i)

def origin (L : ℕ) (s : Finset ℕ) (i : ℕ) :=
  ((heads L s).filter (· ≤ i)).sup id

def before (s : Finset ℕ) (i : ℕ) := (s.filter (· < i)).sup id

variable {L x y d : ℕ} {s : Finset ℕ}

theorem head_iff : x ∈ heads L s ↔ x ∈ s ∧ ∀ j ∈ s, j < x → j+L < x :=
  mem_filter

theorem first_head (L : ℕ) (hs : s.Nonempty) : s.min' hs ∈ heads L s := by
  refine head_iff.mpr ⟨s.min'_mem hs,fun j hj h ↦ ?_⟩
  exact (h.not_ge (s.min'_le j hj)).elim

theorem origin_spec (L : ℕ) (hx : x ∈ s) : origin L s x ∈ heads L s ∧
    origin L s x ≤ x ∧ ∀ i ∈ heads L s, i ≤ x → i ≤ origin L s x := by
  have hs : s.Nonempty := ⟨x,hx⟩
  have hne : ((heads L s).filter (· ≤ x)).Nonempty :=
    ⟨_,mem_filter.mpr ⟨first_head L hs,s.min'_le x hx⟩⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ hne id
  have hh : origin L s x = i := he
  rw [← hh] at hi
  refine ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,?_⟩
  exact fun i hi hi' ↦ Finset.le_sup (f := id) (mem_filter.mpr ⟨hi,hi'⟩)

theorem before_spec (hx : x ∈ s) (hxy : x < y) : before s y ∈ s ∧
    before s y < y ∧ ∀ i ∈ s, i < y → i ≤ before s y := by
  have hne : (s.filter (· < y)).Nonempty := ⟨x,mem_filter.mpr ⟨hx,hxy⟩⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ hne id
  have hh : before s y = i := he
  rw [← hh] at hi
  refine ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,?_⟩
  exact fun i hi hi' ↦ Finset.le_sup (f := id) (mem_filter.mpr ⟨hi,hi'⟩)

theorem linked (hx : x ∈ s) (hy : y ∈ s)
    (h : x+d*(2*L+1) ≤ y)
    (hn : ∀ i ∈ heads L s, i ≤ y → i ≤ x) :
    ∃ g : Finset Span, Jumps L s g ∧ g.card = d ∧ ∀ p ∈ g, x ≤ p.1 ∧ p.2 ≤ y := by
  induction d generalizing x with
  | zero => exact ⟨∅,by constructor <;> simp,rfl,by simp⟩
  | succ d ih =>
    rw [Nat.succ_mul] at h
    let T := s.filter (fun i ↦ x+L < i)
    have hT : T.Nonempty := ⟨y,mem_filter.mpr ⟨hy,by omega⟩⟩
    let z := T.min' hT
    have hz : z ∈ s ∧ x+L < z := mem_filter.mp (T.min'_mem hT)
    have hzy : z ≤ y := T.min'_le _ (mem_filter.mpr ⟨hy,by omega⟩)
    have hn' : ¬ ∀ i ∈ s, i < z → i+L < z :=
      fun ha ↦ (show x < z by omega).not_ge (hn _ (head_iff.mpr ⟨hz.1,ha⟩) hzy)
    push Not at hn'
    obtain ⟨i,hi,hiz,hzi⟩ := hn'
    have hix : i ≤ x+L := le_of_not_gt (fun hl ↦
      hiz.not_ge (T.min'_le _ (mem_filter.mpr ⟨hi,hl⟩)))
    obtain ⟨g,hg,hc,hb⟩ := ih hz.1 (by omega)
      (fun i hi hiy ↦ (hn _ hi hiy).trans (by omega))
    have hne : (x,z) ∉ g := by
      intro hxz
      have hh : z ≤ x := (hb _ hxz).1
      omega
    refine ⟨insert (x,z) g,?_,by rw [card_insert_of_notMem hne,hc],?_⟩
    · constructor
      · intro p hp
        rcases mem_insert.mp hp with rfl|hp
        · exact ⟨hx,hz.1⟩
        · exact hg.ends p hp
      · intro p hp
        rcases mem_insert.mp hp with rfl|hp
        · exact hz.2
        · exact hg.large p hp
      · intro p hp q hq hne'
        rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
        · exact (hne' rfl).elim
        · exact Or.inl (hb q hq).1
        · exact Or.inr (hb p hp).1
        · exact hg.separate _ hp _ hq hne'
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact ⟨le_rfl,hzy⟩
      · exact ⟨le_trans (by omega : x ≤ z) (hb _ hp).1,(hb _ hp).2⟩

#print axioms linked
end
end KiwiLean.P5d.High
