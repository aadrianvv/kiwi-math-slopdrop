import KiwiLean.Wave32_6SteinerSupport.Upper

namespace KiwiLean.Wave32_6

open Finset
variable {V : Type*}

theorem Away.iff_induce_reachable (G : SimpleGraph V) (S : Finset V) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) :
    Away G S u v ↔ (G.induce {w | w ∉ S}).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  constructor
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail a b ha e hb IH =>
      have H : (G.induce {w | w ∉ S}).Adj ⟨a, ha.finish⟩ ⟨b,hb⟩ := e
      exact (IH ha.finish).trans H.reachable
  · intro h
    have H (a b : {w // w ∉ S}) (h : Relation.ReflTransGen (G.induce {w | w ∉ S}).Adj a b) :
        Away G S a.val b.val := by
      induction h with
      | refl => exact .refl a.property
      | @tail a' b' h e IH => exact .tail IH e b'.property
    exact H ⟨u,hu⟩ ⟨v,hv⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp h)

variable [DecidableEq V] [Fintype V]

theorem psdExists (G : SimpleGraph V) : ∃ n : ℕ, ∃ A : Finset V,
    A.card = n ∧ PSDForces G A Finset.univ :=
  ⟨Fintype.card V,Finset.univ,Finset.card_univ,PSDForces.start _⟩

noncomputable def psdNumber (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (psdExists G)

theorem psdNumber_le (G : SimpleGraph V) (A : Finset V) (h : PSDForces G A Finset.univ) :
    psdNumber G ≤ A.card := by
  classical
  exact Nat.find_min' (psdExists G) ⟨A,rfl,h⟩

theorem psdNumber_spec (G : SimpleGraph V) :
    ∃ A : Finset V, A.card = psdNumber G ∧ PSDForces G A Finset.univ := by
  classical
  exact Nat.find_spec (psdExists G)

variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P] [Fintype B]

omit [DecidableEq B] [Fintype B] in
theorem almostAllPoints_card (x y : P) (hxy : x ≠ y) :
    (almostAllPoints (B := B) x y).card = Fintype.card P - 2 := by
  unfold almostAllPoints
  rw [Finset.card_disjSum,Finset.card_empty,add_zero,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ,Finset.card_pair hxy]

theorem TripleSystem.psd_upper (D : TripleSystem P B) (x y : P) (hxy : x ≠ y) :
    PSDForces D.graph (almostAllPoints x y) Finset.univ :=
  PSDForces.by_progress _ _ (D.psd_progress x y hxy)

theorem TripleSystem.psd_exact (D : TripleSystem P B) (hv : 3 ≤ Fintype.card P) :
    psdNumber D.graph = Fintype.card P-2 := by
  classical
  obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card P)
  apply le_antisymm
  · rw [← almostAllPoints_card (B := B) x y hxy]
    exact psdNumber_le _ _ (D.psd_upper x y hxy)
  · by_contra! h
    obtain ⟨A,hc,hf⟩ := psdNumber_spec D.graph
    obtain ⟨v,hv⟩ := (D.haven hv).PSD_lower (hc ▸ h) hf
    exact hv (Finset.mem_univ _)

end KiwiLean.Wave32_6
