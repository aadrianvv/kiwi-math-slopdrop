module

public import KiwiLean.S0714.Cover

@[expose] public section

namespace KiwiLean.S0714

open Elem Relation

noncomputable section

def InDiamond {W : Type} (w : W) (a : Elem W) : Prop :=
  a = base w ∨ a = x w ∨ a = y w ∨ a = z w

theorem inDiamond_base {W : Type} (w : W) : InDiamond w (base w) := Or.inl rfl
theorem inDiamond_x {W : Type} (w : W) : InDiamond w (x w) := Or.inr (Or.inl rfl)
theorem inDiamond_y {W : Type} (w : W) : InDiamond w (y w) := Or.inr (Or.inr (Or.inl rfl))
theorem inDiamond_z {W : Type} (w : W) : InDiamond w (z w) := Or.inr (Or.inr (Or.inr rfl))

def GraphPath {V : Type} (G : SimpleGraph V) (B : Set V) (a b : V) : Prop :=
  ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ G.Adj x y) a b

def ConnectedOn {V : Type} (G : SimpleGraph V) (B : Set V) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, GraphPath G B a b

def BiconnectedOn {V : Type} (G : SimpleGraph V) (B : Set V) : Prop :=
  B.Nonempty ∧ ConnectedOn G B ∧
    ∀ v ∈ B, (B \ {v}).Subsingleton ∨ ConnectedOn G (B \ {v})

def IsBlock {V : Type} (G : SimpleGraph V) (B : Set V) : Prop :=
  BiconnectedOn G B ∧ ∀ C, BiconnectedOn G C → B ⊆ C → C ⊆ B

theorem inDiamond_of_avoidPath {W : Type} [PartialOrder W] {w : W} {a b : Elem W}
    (ha : InDiamond w a)
    (h : ReflTransGen (fun x y => x ≠ base w ∧ y ≠ base w ∧
      (SimpleGraph.hasse (Elem W)).Adj x y) a b) : InDiamond w b := by
  induction h with
  | refl => exact ha
  | @tail b c h hab ih =>
      rcases hab with ⟨hb, hc, hadj⟩
      rcases ih with rfl | rfl | rfl | rfl
      · exact (hb rfl).elim
      · rcases (hasse_x_adj w c).mp hadj with rfl | rfl
        · exact (hc rfl).elim
        · exact inDiamond_y w
      · rcases (hasse_y_adj w c).mp hadj with rfl | rfl
        · exact inDiamond_x w
        · exact inDiamond_z w
      · rcases (hasse_z_adj w c).mp hadj with rfl | rfl
        · exact (hc rfl).elim
        · exact inDiamond_y w

theorem base_mem_of_graphPath {W : Type} [PartialOrder W] {B : Set (Elem W)}
    {w : W} {a b : Elem W} (ha : InDiamond w a) (hb : ¬InDiamond w b)
    (h : GraphPath (SimpleGraph.hasse (Elem W)) B a b) : base w ∈ B := by
  by_contra hw
  apply hb
  apply inDiamond_of_avoidPath ha
  clear hb
  unfold GraphPath at h
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c h hab ih =>
      rcases hab with ⟨hbB, hcB, hadj⟩
      apply ih.tail
      refine ⟨?_, ?_, hadj⟩
      · intro heq
        apply hw
        rw [← heq]
        exact hbB
      · intro heq
        apply hw
        rw [← heq]
        exact hcB

theorem not_mixed_of_biconnected {W : Type} [PartialOrder W] {B : Set (Elem W)}
    {w : W} {a b : Elem W} (hB : BiconnectedOn (SimpleGraph.hasse (Elem W)) B)
    (haB : a ∈ B) (hbB : b ∈ B) (ha : InDiamond w a) (hne : a ≠ base w)
    (hb : ¬InDiamond w b) : False := by
  have hwB : base w ∈ B := base_mem_of_graphPath ha hb (hB.2.1 a haB b hbB)
  have ha' : a ∈ B \ {base w} := ⟨haB, by simpa using hne⟩
  have hb' : b ∈ B \ {base w} := by
    refine ⟨hbB, ?_⟩
    intro heq
    apply hb
    rw [heq]
    exact inDiamond_base w
  have hneab : a ≠ b := by
    intro heq
    apply hb
    rw [← heq]
    exact ha
  have hnotsub : ¬(B \ {base w}).Subsingleton := by
    intro hs
    exact hneab (hs ha' hb')
  have hconn := (hB.2.2 (base w) hwB).resolve_left hnotsub
  have hpath := hconn a ha' b hb'
  have hmem := base_mem_of_graphPath (B := B \ {base w}) ha hb hpath
  exact hmem.2 (by simp)

theorem biconnected_subset_base_or_diamond {W : Type} [PartialOrder W] {B : Set (Elem W)}
    (hB : BiconnectedOn (SimpleGraph.hasse (Elem W)) B) :
    (∀ a ∈ B, ∃ w, a = base w) ∨ ∃ w, ∀ a ∈ B, InDiamond w a := by
  by_cases h : ∀ a ∈ B, ∃ w, a = base w
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨a, haB, ha⟩ := h
    cases a with
    | base w => exact (ha w rfl).elim
    | x w =>
        refine ⟨w, ?_⟩
        intro b hbB
        by_contra hb
        exact not_mixed_of_biconnected hB haB hbB (inDiamond_x w) (by simp) hb
    | y w =>
        refine ⟨w, ?_⟩
        intro b hbB
        by_contra hb
        exact not_mixed_of_biconnected hB haB hbB (inDiamond_y w) (by simp) hb
    | z w =>
        refine ⟨w, ?_⟩
        intro b hbB
        by_contra hb
        exact not_mixed_of_biconnected hB haB hbB (inDiamond_z w) (by simp) hb

end

end KiwiLean.S0714
