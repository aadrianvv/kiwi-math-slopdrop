import KiwiLean.P25b.Operations
import KiwiLean.P25a.CellPalette

/-! R408 §2. Keep the defining names among the points being split.
An unnamed exterior is allowed only at a fresh cell. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a KiwiLean.R418.CanonicalLayers
  KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} [DecidableEq α] {G : GroupOn α} {A B W F V : Finset α}
    {X K : Set α} {m : ℕ}

def Cell (G : GroupOn α) (X : Set α) (A B : Finset α) :=
  ∃ (K : Set α) (a : α), Row G K ∧ a ∈ K ∧ X = fibre G K a ∧ A = insert a B ∧
    B.card = 4 ∧ (B : Set α) ⊆ K ∧ a ∉ B

def TightCut (G : GroupOn α) (m : ℕ) (W : Finset α) :=
  ∃ (X : Set α) (A B : Finset α), A ⊆ W ∧ B ⊆ W ∧ A.card ≤ m ∧ B.card ≤ m ∧
    (side W X).Nonempty ∧ (side W Xᶜ).Nonempty ∧
    (side W X ∪ A).card < W.card ∧ (side W Xᶜ ∪ B).card < W.card ∧
    Supported G X ∧ Stable (guard G A) X ∧ (A = B ∨ Cell G X A B)

theorem tight_balanced (s : Stable (guard G A) X) (sup : Supported G X)
    (sub : A ⊆ W) (small : A.card ≤ m)
    (l : m < (side W X).card) (r : m < (side W Xᶜ).card) : TightCut G m W := by
  have dis : Disjoint (side W X) (side W Xᶜ) :=
    disjoint_left.mpr (fun _ h k => (mem_side.mp k).2 (mem_side.mp h).2)
  have size := congrArg Finset.card (side_union W X)
  rw [card_union_of_disjoint dis] at size
  refine ⟨X,A,A,sub,sub,small,small,card_pos.mp (by omega),card_pos.mp (by omega),?_,?_,
    sup,s,.inl rfl⟩
  · exact lt_of_le_of_lt (card_union_le ..) (by omega)
  exact lt_of_le_of_lt (card_union_le ..) (by omega)

theorem tight_cell [Infinite α] [Countable α] (laws : RowLaws G) (law : TailLaw G)
    (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n)) (row : Row G K)
    (hm : 5 ≤ m) (large : 6 ≤ (side W K).card) : TightCut G m W := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (side W K).card by omega)
  obtain ⟨aw,aa⟩ := mem_side.mp ha
  have five : 5 ≤ ((side W K).erase a).card := by rw [card_erase_of_mem ha]; omega
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq (show 4 ≤ ((side W K).erase a).card by omega)
  obtain ⟨b,hb,out⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < ((side W K).erase a).card by omega)
  obtain ⟨ba,bh⟩ := mem_erase.mp hb
  obtain ⟨bw,ab⟩ := mem_side.mp bh
  let X := fibre G K a
  have ax : a ∈ X := row.self aa
  have bx : b ∉ X := laws.internal row ab ba
  have sw : S ⊆ W := fun _ h => (mem_side.mp (mem_of_mem_erase (sub h))).1
  have sa : (↑S : Set α) ⊆ K := fun _ h => (mem_side.mp (mem_of_mem_erase (sub h))).2
  have notin : a ∉ S := fun k => (mem_erase.mp (sub k)).1 rfl
  have ub : (insert a S).card ≤ m := (card_insert_le ..).trans (by omega)
  refine ⟨X,insert a S,S,insert_subset aw sw,sw,ub,by omega,⟨a,mem_side.mpr ⟨aw,ax⟩⟩,
    ⟨b,mem_side.mpr ⟨bw,bx⟩⟩,?_,?_,laws.cell law cl o row aa,
    laws.named row aa size sa,.inr ⟨K,a,row,aa,rfl,rfl,size,sa,notin⟩⟩
  · apply card_lt_card
    have le : side W X ∪ insert a S ⊆ W :=
      union_subset (fun _ h => (mem_side.mp h).1) (insert_subset aw sw)
    exact ⟨le,fun h => by simpa [ba,out,bx] using h bw⟩
  apply card_lt_card
  have le : side W Xᶜ ∪ S ⊆ W := union_subset (fun _ h => (mem_side.mp h).1) sw
  exact ⟨le,fun h => by simpa [ax,notin] using h aw⟩

/-- Raw edge maps preserve the input colour everywhere. The only
nonidentity edges avoid a cell named by five points. -/
def Raw (G : GroupOn α) (F D : Finset α) (e : α → α) :=
  e = id ∨ ∃ (X : Set α) (A B : Finset α), Cell G X A B ∧ Supported G X ∧
    (D : Set α) ⊆ Xᶜ ∧ Agree (strong G D) Set.univ id e ∧ (∀ z, e z ∉ X) ∧
      Agree (strong G F) Xᶜ id e

/-- A common realization of both inputs, with only a boundedly
named restriction on the right input. -/
def Window (G : GroupOn α) (F E U D : Finset α) (e : α → α) :=
  ∃ (Y : Set α) (N : Finset α), N.card ≤ 5 ∧ Stable (guard G N) Y ∧
    Avoids (strong G D) Y ∧ Agree (P25a.fix (strong G F) (Scope G E U)) Y id e

omit [DecidableEq α] in
theorem Window.id (G : GroupOn α) (F E U D : Finset α) : Window G F E U D id :=
  ⟨Set.univ,∅,by simp,fun _ _ _ _ => Set.mem_univ _,
    fun _ _ _ => ⟨1,Subgroup.one_mem _,Set.mapsTo_univ ..⟩,Agree.refl _ _ _⟩

theorem raw_joint [Countable α] (cl : Closed G) (o : Oligo G Set.univ) (laws : RowLaws G)
    (sup : Supported G X) (s : Stable (guard G A) X) (shape : A = B ∨ Cell G X A B)
    (sa : (A : Set α) ⊆ (F : Set α) ∪ V) (sb : (B : Set α) ⊆ (F : Set α) ∪ V) :
    let E := side F X ∪ A
    let D := side F Xᶜ ∪ B
    ∃ e, Raw G F D e ∧ Window G F E (side V X) D e ∧ Joint G F V E (side V X) D (side V Xᶜ) id e := by
  intro E D
  have names : Stable (guard G E) X := enlarged_stable s _
  have small (Y : Set α) (C : Finset α) (sc : (C : Set α) ⊆ (F : Set α) ∪ V) :
      ((↑(side F Y ∪ C) : Set α) ∪ ↑(side V Y)) ⊆ (F : Set α) ∪ V := by
    rintro z (h|h)
    · exact (mem_union.mp h).elim (fun k => .inl (mem_side.mp k).1) (fun k => sc k)
    exact .inr (mem_side.mp h).1
  have left : Arm G F V E (side V X) X id :=
    arm cl (sup.independent cl names (fun _ h k => mem_union_left _ (mem_side.mpr ⟨h,k⟩)))
      (small X A sa) (Agree.refl _ _ _) (fun _ _ => rfl) (fun _ k => Scope.bound cl names
        (side_sub _ _) k)
  have ext := sup.compl cl o s
  have keep : ∀ z ∈ F, z ∈ Xᶜ → z ∈ D := fun _ h k => mem_union_left _ (mem_side.mpr ⟨h,k⟩)
  have share (Y : Set α) (C : Finset α) : (↑(side F Y ∪ C) : Set α) ⊆ Y ∪ C :=
    fun _ h => (mem_union.mp h).imp_left (fun k => (mem_side.mp k).2)
  rcases shape with eq|cell
  · subst B
    have nd : Stable (guard G D) Xᶜ := enlarged_stable s.compl _
    have right : Arm G F V D (side V Xᶜ) Xᶜ id :=
      arm cl (ext.independent cl nd keep) (small Xᶜ A sb) (Agree.refl _ _ _) (fun _ _ => rfl)
        (fun _ k => Scope.bound cl nd (side_sub _ _) k)
    exact ⟨id,.inl rfl,Window.id _ _ _ _ _,arms_joint cl left right (fun _ h =>
      (share Xᶜ A h).imp_right (fun k => mem_union_right _ k)) (fun _ h =>
      (share X A h).imp_right (fun k => mem_union_right _ k))⟩
  obtain ⟨K,a,row,aa,rfl,rfl,size,sub,out⟩ := cell
  let p : Frame G K D := ⟨laws,row,cl,B,size,sub,subset_union_right⟩
  have fresh : Fresh G K D a := ⟨aa,fun z hz => (mem_union.mp hz).elim
    (fun k => (mem_side.mp k).2) (fun k => laws.internal row (sub k)
      (fun e => out (e ▸ k)))⟩
  let Y := fibre G K a
  obtain ⟨e,mv,away,unchanged⟩ := (avoids_cell p o fresh).embedding (side_sub V _)
  have right : Arm G F V D (side V Yᶜ) Yᶜ e :=
    arm cl (p.independent fresh ext keep) (small Yᶜ B sb) mv unchanged
      (fun z _ => Or.inl (away z))
  have extra : (E : Set α) ⊆ Y ∪ D := by
    intro z hz
    rcases share Y (insert a B) hz with k|k
    · exact .inl k
    rcases mem_insert.mp k with rfl|u
    · exact .inl (row.self aa)
    exact .inr (mem_union_right _ u)
  have both : Agree (P25a.fix (strong G F) (Scope G E (side V Y))) Yᶜ id e := by
    intro T ht
    obtain ⟨g,hg,b⟩ := mv T (Set.subset_univ _)
    obtain ⟨f,hf,w⟩ := lift_named cl (p.independent fresh ext keep) T
      (fun _ hz => Or.inl (ht hz)) g hg (by
        intro z hz
        have ez : g z = e z := b z hz
        rw [ez]
        exact .inl (away z))
    refine ⟨f,⟨hf.1,?_⟩,fun z hz => (w z hz).trans (b z hz)⟩
    intro z hz
    apply hf.2
    rw [compl_compl]
    exact (left.bound hz).elim Or.inl (fun h => extra h)
  refine ⟨e,.inr ⟨Y,insert a B,B,⟨K,a,row,aa,rfl,rfl,size,sub,out⟩,sup,
    fun z hz => fresh.2 z hz,mv,away,both.weaken (fun _ h => h.1)⟩,
    ⟨Yᶜ,insert a B,(card_insert_le ..).trans (by omega),s.compl,avoids_cell p o fresh,both⟩,
    arms_joint cl left right ?_ extra⟩
  exact fun _ h => (share Yᶜ B h).imp_right (fun k => mem_union_right _ (mem_insert_of_mem k))

#print axioms tight_cell
#print axioms raw_joint
end KiwiLean.P25b
