import KiwiLean.S0696.EdgeCounts
import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

namespace KiwiLean.S0696

open Finset

noncomputable section

variable {D : ℕ}

abbrev ValidOrderedTriangle (D : ℕ) :=
  {t : OrderedTriangle D // t.i = t.j ∨ t.i = next t.j}

def orderedTriangleFinset (t : OrderedTriangle D) : Finset (Vertex D (2 * D + 1)) := by
  classical
  exact {t.a, t.b, t.d}

lemma orderedTriangleFinset_is3Clique (t : ValidOrderedTriangle D) (hD : 3 ≤ D) :
    (s0696Graph D).IsNClique 3 (orderedTriangleFinset t.1) := by
  classical
  rw [orderedTriangleFinset, SimpleGraph.is3Clique_triple_iff]
  exact ⟨orderedTriangle_ab_adj t.1, orderedTriangle_ad_adj t.1,
    ((orderedTriangle_adjacencies_iff_index t.1 hD).mpr t.2).2.1⟩

lemma adj_tag_ne {a b : Vertex D (2 * D + 1)} (h : (s0696Graph D).Adj a b) :
    a.tag ≠ b.tag := by
  rcases a with ⟨ta, x, hx⟩
  rcases b with ⟨tb, y, hy⟩
  cases ta <;> cases tb <;> simp_all [s0696Graph, tripartiteGraphVec, tripartiteAdjVec]

lemma exists_validOrderedTriangle_of_is3Clique {s : Finset (Vertex D (2 * D + 1))}
    (hs : (s0696Graph D).IsNClique 3 s) (hD : 3 ≤ D) :
    ∃ t : ValidOrderedTriangle D, orderedTriangleFinset t.1 = s := by
  classical
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨a, b, d, hab, had, hbd, hsEq⟩ := hs
  rw [hsEq]
  have habne : a.tag ≠ b.tag := adj_tag_ne hab
  have hadne : a.tag ≠ d.tag := adj_tag_ne had
  have hbdne : b.tag ≠ d.tag := adj_tag_ne hbd
  generalize hta : a.tag = ta
  generalize htb : b.tag = tb
  generalize htd : d.tag = td
  cases ta <;> cases tb <;> cases td <;>
    first
    | exact (habne (hta.trans htb.symm)).elim
    | exact (hadne (hta.trans htd.symm)).elim
    | exact (hbdne (htb.trans htd.symm)).elim
    | (obtain ⟨t, ha, hb, hd, ht⟩ :=
        exists_orderedTriangle_of_adj hta htb htd hab hbd had hD
       refine ⟨⟨t, ht⟩, ?_⟩
       ext x
       aesop (add simp [orderedTriangleFinset]))
    | (obtain ⟨t, ha, hb, hd, ht⟩ :=
        exists_orderedTriangle_of_adj hta htd htb had hbd.symm hab hD
       refine ⟨⟨t, ht⟩, ?_⟩
       ext x
       aesop (add simp [orderedTriangleFinset]))
    | (obtain ⟨t, ha, hb, hd, ht⟩ :=
        exists_orderedTriangle_of_adj htb hta htd hab.symm had hbd hD
       refine ⟨⟨t, ht⟩, ?_⟩
       ext x
       aesop (add simp [orderedTriangleFinset]))
    | (obtain ⟨t, ha, hb, hd, ht⟩ :=
        exists_orderedTriangle_of_adj htd hta htb had.symm hab hbd.symm hD
       refine ⟨⟨t, ht⟩, ?_⟩
       ext x
       aesop (add simp [orderedTriangleFinset]))
    | (obtain ⟨t, ha, hb, hd, ht⟩ :=
        exists_orderedTriangle_of_adj htb htd hta hbd had.symm hab.symm hD
       refine ⟨⟨t, ht⟩, ?_⟩
       ext x
       aesop (add simp [orderedTriangleFinset]))
    | (obtain ⟨t, ha, hb, hd, ht⟩ :=
        exists_orderedTriangle_of_adj htd htb hta hbd.symm hab.symm had.symm hD
       refine ⟨⟨t, ht⟩, ?_⟩
       ext x
       aesop (add simp [orderedTriangleFinset]))

@[simp] lemma orderedTriangle_a_tag (t : OrderedTriangle D) : t.a.tag = .A := rfl
@[simp] lemma orderedTriangle_b_tag (t : OrderedTriangle D) : t.b.tag = .B := rfl
@[simp] lemma orderedTriangle_d_tag (t : OrderedTriangle D) : t.d.tag = .D := rfl

lemma orderedTriangle_a_eq_of_finset_eq {t u : OrderedTriangle D}
    (h : orderedTriangleFinset t = orderedTriangleFinset u) : t.a = u.a := by
  classical
  have hm : t.a ∈ orderedTriangleFinset u := by
    rw [← h]
    simp [orderedTriangleFinset]
  simp only [orderedTriangleFinset, mem_insert, mem_singleton] at hm
  rcases hm with ha | hb | hd
  · exact ha
  · have ht := congrArg Vertex.tag hb
    simp at ht
  · have ht := congrArg Vertex.tag hd
    simp at ht

lemma orderedTriangle_b_eq_of_finset_eq {t u : OrderedTriangle D}
    (h : orderedTriangleFinset t = orderedTriangleFinset u) : t.b = u.b := by
  classical
  have hm : t.b ∈ orderedTriangleFinset u := by
    rw [← h]
    simp [orderedTriangleFinset]
  simp only [orderedTriangleFinset, mem_insert, mem_singleton] at hm
  rcases hm with ha | hb | hd
  · have ht := congrArg Vertex.tag ha
    simp at ht
  · exact hb
  · have ht := congrArg Vertex.tag hd
    simp at ht

lemma orderedTriangle_d_eq_of_finset_eq {t u : OrderedTriangle D}
    (h : orderedTriangleFinset t = orderedTriangleFinset u) : t.d = u.d := by
  classical
  have hm : t.d ∈ orderedTriangleFinset u := by
    rw [← h]
    simp [orderedTriangleFinset]
  simp only [orderedTriangleFinset, mem_insert, mem_singleton] at hm
  rcases hm with ha | hb | hd
  · have ht := congrArg Vertex.tag ha
    simp at ht
  · have ht := congrArg Vertex.tag hb
    simp at ht
  · exact hd

lemma orderedTriangle_eq_of_finset_eq {t u : OrderedTriangle D} (hD : 3 ≤ D)
    (h : orderedTriangleFinset t = orderedTriangleFinset u) : t = u := by
  have ha := orderedTriangle_a_eq_of_finset_eq h
  have hb := orderedTriangle_b_eq_of_finset_eq h
  have hd := orderedTriangle_d_eq_of_finset_eq h
  have hx : t.x = u.x := congrArg Vertex.coord ha
  have hi : t.i = u.i := by
    apply modCycleVec_injective D
    have hc := congrArg Vertex.coord hb
    change t.x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) t.i) =
      u.x + modVec (2 * D + 1) (cycleVec (deletedGrayVectors D) u.i) at hc
    rw [hx] at hc
    exact add_left_cancel hc
  have hj : t.j = u.j := by
    apply modCycleSum_injective D hD
    have hc := congrArg Vertex.coord hd
    change t.x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) t.j) =
      u.x + modVec (2 * D + 1) (cycleSum (deletedGrayVectors D) u.j) at hc
    rw [hx] at hc
    exact add_left_cancel hc
  cases t
  cases u
  simp_all

local instance triangleNeZero (D : ℕ) : NeZero (2 * D + 1) := ⟨by omega⟩

local instance triangleLayerTagFintype : Fintype LayerTag where
  elems := {.A, .B, .D}
  complete := by
    intro x
    cases x <;> simp

local instance triangleCoordWithSumFintype (D : ℕ) (s : ZMod (2 * D + 1)) :
    Fintype (coordWithSum D (2 * D + 1) s) := by
  classical
  exact Fintype.ofFinite _

local instance triangleVertexFintype (D : ℕ) : Fintype (Vertex D (2 * D + 1)) :=
  Fintype.ofEquiv _ (vertexEquiv D (2 * D + 1)).symm

local instance triangleGraphAdjDecidable (D : ℕ) : DecidableRel (s0696Graph D).Adj := by
  classical
  exact Classical.decRel _

local instance triangleVertexDecidableEq (D : ℕ) : DecidableEq (Vertex D (2 * D + 1)) :=
  Classical.decEq _

def orderedTriangleClique (t : ValidOrderedTriangle D) (hD : 3 ≤ D) :
    {s // s ∈ (s0696Graph D).cliqueFinset 3} :=
  ⟨orderedTriangleFinset t.1, SimpleGraph.mem_cliqueFinset_iff.mpr
    (orderedTriangleFinset_is3Clique t hD)⟩

lemma orderedTriangleClique_injective (hD : 3 ≤ D) :
    Function.Injective (fun t ↦ orderedTriangleClique (D := D) t hD) := by
  intro t u h
  apply Subtype.ext
  apply orderedTriangle_eq_of_finset_eq hD
  exact congrArg Subtype.val h

lemma orderedTriangleClique_surjective (hD : 3 ≤ D) :
    Function.Surjective (fun t ↦ orderedTriangleClique (D := D) t hD) := by
  rintro ⟨s, hs⟩
  rw [SimpleGraph.mem_cliqueFinset_iff] at hs
  obtain ⟨t, ht⟩ := exists_validOrderedTriangle_of_is3Clique hs hD
  exact ⟨t, Subtype.ext ht⟩

def validOrderedTriangleCliqueEquiv (hD : 3 ≤ D) :
    ValidOrderedTriangle D ≃ {s // s ∈ (s0696Graph D).cliqueFinset 3} :=
  Equiv.ofBijective _ ⟨orderedTriangleClique_injective hD, orderedTriangleClique_surjective hD⟩

lemma orderedTriangle_ext {t u : OrderedTriangle D}
    (hx : t.x = u.x) (hi : t.i = u.i) (hj : t.j = u.j) : t = u := by
  cases t
  cases u
  simp_all

lemma next_ne_self {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : next i ≠ i := by
  intro h
  exact next_next_ne_self hd i ((congrArg next h).trans h)

abbrev OrderedTriangleParams (D : ℕ) :=
  coordWithSum D (2 * D + 1) 0 × Fin (deletedGrayVectors D).length × Bool

def validOrderedTriangleToParams (t : ValidOrderedTriangle D) : OrderedTriangleParams D :=
  (⟨t.1.x, t.1.hx⟩, t.1.j, if t.1.i = next t.1.j then true else false)

def orderedTriangleParamsToValid (p : OrderedTriangleParams D) : ValidOrderedTriangle D :=
  ⟨⟨p.1.1, p.1.2, if p.2.2 then next p.2.1 else p.2.1, p.2.1⟩, by
    cases p.2.2 <;> simp⟩

def validOrderedTriangleParamsEquiv (hD : 3 ≤ D) :
    ValidOrderedTriangle D ≃ OrderedTriangleParams D where
  toFun := validOrderedTriangleToParams
  invFun := orderedTriangleParamsToValid
  left_inv t := by
    apply Subtype.ext
    apply orderedTriangle_ext
    · rfl
    · by_cases hi : t.1.i = next t.1.j
      · simp [validOrderedTriangleToParams, orderedTriangleParamsToValid, hi]
      · have hij : t.1.i = t.1.j := t.2.resolve_right hi
        simp [validOrderedTriangleToParams, orderedTriangleParamsToValid, hij]
        intro h
        exact h.symm
    · rfl
  right_inv p := by
    rcases p with ⟨x, j, b⟩
    cases b
    · have hn : j ≠ next j := (next_ne_self (three_le_length_deletedGrayVectors D hD) j).symm
      simp [validOrderedTriangleToParams, orderedTriangleParamsToValid, hn]
    · simp [validOrderedTriangleToParams, orderedTriangleParamsToValid]

local instance orderedTriangleFinite (D : ℕ) : Finite (OrderedTriangle D) := by
  apply Finite.of_injective (fun t : OrderedTriangle D ↦ (t.x, t.i, t.j))
  intro t u h
  apply orderedTriangle_ext
  · exact congrArg (fun p ↦ p.1) h
  · exact congrArg (fun p ↦ p.2.1) h
  · exact congrArg (fun p ↦ p.2.2) h

local instance orderedTriangleFintype (D : ℕ) : Fintype (OrderedTriangle D) := by
  classical
  exact Fintype.ofFinite _

local instance validOrderedTriangleFintype (D : ℕ) : Fintype (ValidOrderedTriangle D) := by
  classical
  exact Fintype.ofFinite _

local instance cliqueTriangleFintype (D : ℕ) :
    Fintype {s // s ∈ (s0696Graph D).cliqueFinset 3} := by
  classical
  exact Fintype.ofFinite _

lemma card_validOrderedTriangle (hD : 3 ≤ D) :
    Fintype.card (ValidOrderedTriangle D) =
      (2 * D + 1) ^ (D - 1) * (deletedGrayVectors D).length * 2 := by
  rw [Fintype.card_congr (validOrderedTriangleParamsEquiv hD)]
  simp only [OrderedTriangleParams, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, card_coordWithSum D (2 * D + 1) 0 (by omega)]
  ring

lemma is3Clique_iff_exists_validOrderedTriangle (hD : 3 ≤ D)
    {s : Finset (Vertex D (2 * D + 1))} :
    (s0696Graph D).IsNClique 3 s ↔
      ∃ t : ValidOrderedTriangle D, orderedTriangleFinset t.1 = s := by
  constructor
  · exact fun hs ↦ exists_validOrderedTriangle_of_is3Clique hs hD
  · rintro ⟨t, rfl⟩
    exact orderedTriangleFinset_is3Clique t hD

lemma card_cliqueFinset_s0696Graph (hD : 3 ≤ D) :
    ((s0696Graph D).cliqueFinset 3).card =
      2 * (2 * D + 1) ^ (D - 1) * (D.factorial - 1) := by
  calc
    ((s0696Graph D).cliqueFinset 3).card =
        Fintype.card {s // s ∈ (s0696Graph D).cliqueFinset 3} :=
      (Fintype.card_of_subtype _ (fun _ ↦ Iff.rfl)).symm
    _ = Fintype.card (ValidOrderedTriangle D) :=
      (Fintype.card_congr (validOrderedTriangleCliqueEquiv hD)).symm
    _ = (2 * D + 1) ^ (D - 1) * (deletedGrayVectors D).length * 2 :=
      card_validOrderedTriangle hD
    _ = 2 * (2 * D + 1) ^ (D - 1) * (D.factorial - 1) := by
      rw [length_deletedGrayVectors D hD]
      ring

end

end KiwiLean.S0696
