module

public import KiwiLean.Wave45_5Core
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace KiwiLean.Wave45_5

open Finset
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

omit [DecidableEq V] in
@[simp] theorem edgeWeight_mk (x y : V) :
    edgeWeight G s(x,y) = min (G.degree x) (G.degree y) := rfl

def layerVertices (t : ℕ) : Finset V := univ.filter fun v => t ≤ G.degree v

def layerEdges (t : ℕ) : Finset (Sym2 V) := G.edgeFinset.filter fun e => t ≤ edgeWeight G e

def insideEdges (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e.toFinset, v ∈ X

@[simp] theorem mem_insideEdges_mk (X : Finset V) (x y : V) :
    s(x,y) ∈ insideEdges G X ↔ G.Adj x y ∧ x ∈ X ∧ y ∈ X := by
  simp [insideEdges]

def planarCap (k : ℕ) : ℕ := if k < 3 then k.choose 2 else 3*k-6

/-- The Euler edge cap for each vertex-induced subgraph. -/
def EulerCap : Prop := ∀ X : Finset V, (insideEdges G X).card ≤ planarCap X.card

def LayerEuler : Prop :=
  ∀ t : ℕ, (layerEdges G t).card ≤ planarCap (layerVertices G t).card

theorem layerEdges_eq_inside (t : ℕ) :
    layerEdges G t = insideEdges G (layerVertices G t) := by
  ext e
  obtain ⟨x,y⟩ := e
  simp [layerEdges, layerVertices]

theorem layerEuler_of_eulerCap (h : EulerCap G) : LayerEuler G := by
  intro t
  rw [layerEdges_eq_inside]
  exact h _

omit [DecidableEq V] in
theorem edgeWeight_le_card (e : Sym2 V) : edgeWeight G e ≤ G.edgeFinset.card := by
  obtain ⟨x,y⟩ := e
  simp only [edgeWeight_mk]
  exact (min_le_left _ _).trans (G.degree_le_card_edgeFinset x)

private theorem sum_thresholds {s m : ℕ} (h : s ≤ m) :
    (∑ t ∈ Icc 1 m, if t ≤ s then 1 else 0) = s := by
  rw [← sum_filter]
  have he : (Icc 1 m).filter (fun t => t ≤ s) = Icc 1 s := by
    ext t
    simp only [mem_filter, mem_Icc]
    exact ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht => ⟨⟨ht.1, ht.2.trans h⟩, ht.2⟩⟩
  rw [he]
  simp

omit [DecidableEq V] in
theorem specialty_eq_sum_layers :
    specialty G = ∑ t ∈ Icc 1 G.edgeFinset.card, (layerEdges G t).card := by
  unfold specialty
  simp only [layerEdges, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  exact (sum_thresholds (edgeWeight_le_card G e)).symm

omit [DecidableEq V] in
theorem sum_layerVertices :
    ∑ t ∈ Icc 1 G.edgeFinset.card, (layerVertices G t).card = 2 * G.edgeFinset.card := by
  simp only [layerVertices, card_filter]
  rw [sum_comm, ← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro v _
  exact sum_thresholds (G.degree_le_card_edgeFinset v)

omit [DecidableEq V] in
theorem layerEdges_one : layerEdges G 1 = G.edgeFinset := by
  ext e
  obtain ⟨x,y⟩ := e
  simp only [layerEdges, mem_filter, edgeWeight_mk, le_min_iff, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet]
  refine ⟨And.left, fun h => ⟨h, ?_, ?_⟩⟩
  · exact (G.degree_pos_iff_exists_adj x).mpr ⟨y, h⟩
  · exact (G.degree_pos_iff_exists_adj y).mpr ⟨x, h.symm⟩

theorem specialty_plus_topThree_add_one_le (hEuler : LayerEuler G)
    (hm : G.edgeFinset.card ≤ 32) (hn : 13 ≤ (layerVertices G 1).card)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (habDeg : G.degree b ≤ G.degree a) (hbcDeg : G.degree c ≤ G.degree b)
    (htop : ∀ v, v ≠ a → v ≠ b → v ≠ c → G.degree v ≤ G.degree c) :
    specialty G + (3*G.degree a + 2*G.degree b + G.degree c) + 1 ≤
      6*G.edgeFinset.card := by
  let M := G.edgeFinset.card
  let p : ℕ → ℕ := fun t =>
    3*(if t ≤ G.degree a then 1 else 0) +
    2*(if t ≤ G.degree b then 1 else 0) +
    (if t ≤ G.degree c then 1 else 0)
  have hp : ∑ t ∈ Icc 1 M, p t = 3*G.degree a + 2*G.degree b + G.degree c := by
    simp only [p, sum_add_distrib, ← mul_sum]
    rw [sum_thresholds (G.degree_le_card_edgeFinset a),
      sum_thresholds (G.degree_le_card_edgeFinset b),
      sum_thresholds (G.degree_le_card_edgeFinset c)]
  have hM : 1 ≤ M := by
    by_contra! hz
    have hz' : (layerVertices G 1).card = 0 := by
      rw [card_eq_zero, layerVertices, filter_eq_empty_iff]
      intro x _
      have h := G.degree_le_card_edgeFinset x
      change G.degree x ≤ M at h
      omega
    omega
  have hOne : ∑ t ∈ Icc 1 M, (if t = 1 then 1 else 0 : ℕ) = 1 := by
    rw [sum_eq_single 1]
    · simp
    · intro t _ ht
      simp [ht]
    · simp [hM]
  have hpoint (t : ℕ) :
      (layerEdges G t).card + p t + (if t = 1 then 1 else 0) ≤
        3*(layerVertices G t).card := by
    by_cases ht : t = 1
    · subst t
      rw [layerEdges_one]
      dsimp [p]
      split <;> split <;> split <;> omega
    · simp only [ht, ↓reduceIte, add_zero]
      by_cases hc' : t ≤ G.degree c
      · have hs : ({a,b,c} : Finset V) ⊆ layerVertices G t := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [layerVertices, hc', hc'.trans hbcDeg,
            hc'.trans (hbcDeg.trans habDeg)]
        have hk := card_le_card hs
        simp [hab, hac, hbc] at hk
        have h := hEuler t
        simp only [planarCap, show ¬(layerVertices G t).card < 3 by omega,
          ↓reduceIte] at h
        simp [p, hc', hc'.trans hbcDeg, hc'.trans (hbcDeg.trans habDeg)]
        omega
      · by_cases hb' : t ≤ G.degree b
        · have hs : layerVertices G t = {a,b} := by
            ext x
            simp only [layerVertices, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            constructor
            · intro hx
              by_contra! h
              by_cases hxc : x = c
              · exact hc' (hxc ▸ hx)
              · exact hc' (hx.trans (htop x h.1 h.2 hxc))
            · rintro (rfl | rfl)
              · exact hb'.trans habDeg
              · exact hb'
          have h := hEuler t
          rw [hs] at h ⊢
          simp [hab, planarCap] at h
          simp [p, hb', hb'.trans habDeg, hc', hab]
          omega
        · by_cases ha' : t ≤ G.degree a
          · have hs : layerVertices G t = {a} := by
              ext x
              simp only [layerVertices, mem_filter, mem_univ, true_and, mem_singleton]
              constructor
              · intro hx
                by_contra! h
                by_cases hxb : x = b
                · exact hb' (hxb ▸ hx)
                by_cases hxc : x = c
                · exact hc' (hxc ▸ hx)
                exact hc' (hx.trans (htop x h hxb hxc))
              · rintro rfl
                exact ha'
            have h := hEuler t
            rw [hs] at h ⊢
            simp [planarCap] at h
            simp [p, ha', hb', hc']
            omega
          · have hs : layerVertices G t = ∅ := by
              rw [layerVertices, filter_eq_empty_iff]
              intro x _ hx
              by_cases hxa : x = a
              · exact ha' (hxa ▸ hx)
              by_cases hxb : x = b
              · exact hb' (hxb ▸ hx)
              by_cases hxc : x = c
              · exact hc' (hxc ▸ hx)
              exact hc' (hx.trans (htop x hxa hxb hxc))
            have h := hEuler t
            rw [hs] at h ⊢
            simp [planarCap] at h
            simp [p, ha', hb', hc', h]
  have h := sum_le_sum (s := Icc 1 M) (fun t _ => hpoint t)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← specialty_eq_sum_layers G,
    sum_layerVertices G, hp, hOne] at h
  omega

/-- The degree-profile bound for a cut. Integer division is used only for
nonnegative degree sums in the nonempty-side case. -/
def layerCap (m h l DH : ℕ) : ℤ :=
  let DL : ℤ := 2*(m:ℤ)-(DH:ℤ)
  if h=0 then 0 else if l=0 then min (planarCap h : ℤ) ((DH:ℤ)/2) else
    min (min (planarCap h : ℤ) ((DH:ℤ)/2))
      (min (((DH:ℤ)-1)/2) (min ((m:ℤ)-l)
        ((m:ℤ)-DL + min (planarCap l : ℤ) ((DL-1)/2))))


/-- Edges joining the two opposite sides of a vertex cut. -/
def crossEdges (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset \ (insideEdges G X ∪ insideEdges G Xᶜ)

@[simp] theorem mem_crossEdges_mk (X : Finset V) (x y : V) :
    s(x,y) ∈ crossEdges G X ↔ G.Adj x y ∧
      ((x∈X ∧ y∉X) ∨ (x∉X ∧ y∈X)) := by
  simp only [crossEdges, mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    mem_union, mem_insideEdges_mk, mem_compl]
  tauto

theorem insideEdges_subset (X : Finset V) : insideEdges G X ⊆ G.edgeFinset :=
  filter_subset _ _

theorem card_inside_cross_add (X : Finset V) :
    (insideEdges G X).card + (insideEdges G Xᶜ).card + (crossEdges G X).card =
      G.edgeFinset.card := by
  have hd : Disjoint (insideEdges G X) (insideEdges G Xᶜ) := by
    rw [disjoint_left]
    intro e he hf
    obtain ⟨x,y⟩ := e
    exact (mem_compl.mp ((mem_insideEdges_mk G Xᶜ x y).1 hf).2.1)
      ((mem_insideEdges_mk G X x y).1 he).2.1
  rw [← card_union_of_disjoint hd, crossEdges]
  have hs := union_subset (insideEdges_subset G X) (insideEdges_subset G Xᶜ)
  rw [card_sdiff_of_subset hs]
  have := card_le_card hs
  omega

theorem degree_sum_side (X : Finset V) :
    (∑ v ∈ X, G.degree v) = 2*(insideEdges G X).card + (crossEdges G X).card := by
  conv_lhs =>
    congr
    · skip
    · intro v
      rw [← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter v, card_filter]
  rw [sum_comm]
  have hi : 2 * (insideEdges G X).card =
      ∑ e ∈ G.edgeFinset, if ∀ v ∈ e.toFinset, v ∈ X then 2 else 0 := by
    rw [← sum_filter]
    change 2 * (insideEdges G X).card = ∑ _e ∈ insideEdges G X, 2
    simp [mul_comm]
  have hc : crossEdges G X =
      G.edgeFinset.filter (fun e => ¬(∀ v ∈ e.toFinset, v ∈ X) ∧
        ¬(∀ v ∈ e.toFinset, v ∈ Xᶜ)) := by
    ext e
    simp only [crossEdges, insideEdges, mem_sdiff, mem_filter, mem_union]
    tauto
  have hc' : (crossEdges G X).card =
      ∑ e ∈ G.edgeFinset, if ¬(∀ v ∈ e.toFinset, v ∈ X) ∧
        ¬(∀ v ∈ e.toFinset, v ∈ Xᶜ) then 1 else 0 := by
    rw [hc, card_filter]
  rw [hi, hc', ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  obtain ⟨x,y⟩ := e
  have hA : G.Adj x y := by
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
  have hxy := hA.ne
  have hef : (X.filter fun v => v ∈ s(x,y)).card =
      (if x∈X then 1 else 0) + (if y∈X then 1 else 0) := by
    by_cases hx : x∈X <;> by_cases hy : y∈X
    · have heq : X.filter (fun v => v ∈ s(x,y)) = {x,y} := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
        grind
      rw [heq]
      simp [hxy, hx, hy]
    · have heq : X.filter (fun v => v ∈ s(x,y)) = {x} := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, mem_singleton]
        grind
      rw [heq]
      simp [hx, hy]
    · have heq : X.filter (fun v => v ∈ s(x,y)) = {y} := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, mem_singleton]
        grind
      rw [heq]
      simp [hx, hy]
    · have heq : X.filter (fun v => v ∈ s(x,y)) = ∅ := by
        ext v
        simp only [mem_filter, Sym2.mem_iff, notMem_empty]
        grind
      rw [heq]
      simp [hx, hy]
  rw [← card_filter, hef]
  by_cases hx : x∈X <;> by_cases hy : y∈X <;> simp [hx, hy]

private theorem walk_crosses {X : Finset V} {x y : V} (p : G.Walk x y)
    (hx : x∈X) (hy : y∉X) : (crossEdges G X).Nonempty := by
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b c hab p ih =>
    by_cases hb : b∈X
    · exact ih hb hy
    · exact ⟨s(a,b), (mem_crossEdges_mk G X a b).2 ⟨hab, Or.inl ⟨hx,hb⟩⟩⟩

theorem crossEdges_nonempty_of_connected (hconn : G.Connected) {X : Finset V}
    (hx : X.Nonempty) (hb : Xᶜ.Nonempty) : (crossEdges G X).Nonempty := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hb
  obtain ⟨p⟩ := hconn x y
  exact walk_crosses G p hx (mem_compl.mp hy)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem exists_parent (hconn : G.Connected) {v r : V} (hne : v ≠ r) :
    ∃ w, G.Adj v w ∧ G.dist w r < G.dist v r := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v r
  cases p with
  | nil => contradiction
  | @cons v w r hvw q =>
    exact ⟨w, hvw, by
      have hq := SimpleGraph.dist_le q
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega⟩

/-- Shortest paths rooted in the chosen side assign distinct incident edges
to all vertices outside it. -/
theorem complement_card_le_edges_touching (hconn : G.Connected)
    {X : Finset V} (hn : X.Nonempty) :
    (Xᶜ : Finset V).card ≤ (G.edgeFinset \ insideEdges G X).card := by
  classical
  obtain ⟨r, hr⟩ := hn
  have hp (v : (Xᶜ : Finset V)) : ∃ w, G.Adj v w ∧ G.dist w r < G.dist v r :=
    exists_parent G hconn (fun h => mem_compl.mp v.prop (h ▸ hr))
  choose parent hAdj hDist using hp
  let mapEdge (v : (Xᶜ : Finset V)) : Sym2 V := s(v.val,parent v)
  have hmem (v : (Xᶜ : Finset V)) : mapEdge v ∈ G.edgeFinset \ insideEdges G X := by
    simp only [mapEdge, mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      mem_insideEdges_mk]
    exact ⟨hAdj v, fun h => mem_compl.mp v.prop h.2.1⟩
  have hinj : Function.Injective mapEdge := by
    intro v w he
    change s(v.val,parent v) = s(w.val,parent w) at he
    rcases (Sym2.mk_eq_mk_iff (p := (v.val,parent v)) (q := (w.val,parent w))).mp he with he | he
    · exact Subtype.ext (congrArg Prod.fst he)
    · have h1 : v.val = parent w := congrArg Prod.fst he
      have h2 : parent v = w.val := congrArg Prod.snd he
      have hv := hDist v
      have hw := hDist w
      change G.dist (parent v) r < G.dist v.val r at hv
      change G.dist (parent w) r < G.dist w.val r at hw
      rw [h2] at hv
      rw [← h1] at hw
      omega
  let e : (Xᶜ : Finset V) ↪ ↥(G.edgeFinset \ insideEdges G X) :=
    ⟨fun v => ⟨mapEdge v, hmem v⟩, fun _ _ h => hinj (congrArg Subtype.val h)⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_embedding e

theorem inside_card_le_layerCap (hconn : G.Connected) (hEuler : EulerCap G)
    (X : Finset V) : ((insideEdges G X).card : ℤ) ≤ layerCap G.edgeFinset.card X.card
      (Fintype.card V - X.card) (∑ v ∈ X, G.degree v) := by
  rw [← card_compl]
  have hside := degree_sum_side G X
  have hc := card_inside_cross_add G X
  have hP := hEuler X
  have hPc := hEuler Xᶜ
  have hsideC := degree_sum_side G Xᶜ
  rw [show crossEdges G Xᶜ = crossEdges G X by simp [crossEdges, union_comm]] at hsideC
  have htotal := sum_add_sum_compl X (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at htotal
  by_cases hx : X.card = 0
  · rw [card_eq_zero] at hx
    subst X
    have hzero : (insideEdges G (∅ : Finset V)).card ≤ 0 := by
      simpa [planarCap] using hP
    simp only [layerCap, card_empty, ↓reduceIte]
    exact_mod_cast hzero
  · by_cases hl : (Xᶜ : Finset V).card = 0
    · simp only [layerCap, hx, hl, ↓reduceIte, le_min_iff]
      constructor <;> omega
    · have hn := card_pos.mp (Nat.pos_of_ne_zero hx)
      have hnc := card_pos.mp (Nat.pos_of_ne_zero hl)
      have hcross := card_pos.mpr (crossEdges_nonempty_of_connected G hconn hn hnc)
      have htouch := complement_card_le_edges_touching G hconn hn
      rw [card_sdiff_of_subset (insideEdges_subset G X)] at htouch
      simp only [layerCap, hx, hl, ↓reduceIte, le_min_iff, add_min]
      constructor
      · constructor <;> omega
      · refine ⟨by omega, by omega, ?_, by omega⟩
        omega

theorem layer_card_le (hconn : G.Connected) (hEuler : EulerCap G) (t : ℕ) :
    ((layerEdges G t).card : ℤ) ≤ layerCap G.edgeFinset.card (layerVertices G t).card
      (Fintype.card V - (layerVertices G t).card) (∑ v ∈ layerVertices G t, G.degree v) := by
  rw [layerEdges_eq_inside]
  exact inside_card_le_layerCap G hconn hEuler _

theorem edge_count_le_planarCap (hEuler : EulerCap G) :
    G.edgeFinset.card ≤ planarCap (Fintype.card V) := by
  have h := hEuler (univ : Finset V)
  simpa [insideEdges] using h

theorem minimum_order_le_card (hEuler : EulerCap G) (hm : 10 ≤ G.edgeFinset.card) :
    (G.edgeFinset.card + 8) / 3 ≤ Fintype.card V := by
  have hcap := edge_count_le_planarCap G hEuler
  have hn : 3 ≤ Fintype.card V := by
    by_contra! h
    have hf : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 := by omega
    have h0 : planarCap 0 = 0 := by decide
    have h1 : planarCap 1 = 0 := by decide
    have h2 : planarCap 2 = 1 := by decide
    rcases hf with hf | hf | hf <;> simp only [hf, h0, h1, h2] at hcap <;> omega
  simp only [planarCap, show ¬Fintype.card V < 3 by omega, ↓reduceIte] at hcap
  omega

theorem connected_card_le_edge_add_one (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  obtain ⟨v⟩ := hconn.nonempty
  have hz : insideEdges G ({v} : Finset V) = ∅ := by
    ext e
    obtain ⟨x,y⟩ := e
    simp only [mem_insideEdges_mk, mem_singleton, notMem_empty, iff_false]
    rintro ⟨h,rfl,rfl⟩
    exact h.ne rfl
  have h := complement_card_le_edges_touching G hconn (singleton_nonempty v)
  rw [hz, sdiff_empty, card_compl, card_singleton] at h
  omega

#print axioms specialty_eq_sum_layers
#print axioms specialty_plus_topThree_add_one_le
#print axioms layer_card_le
#print axioms minimum_order_le_card
#print axioms connected_card_le_edge_add_one

end KiwiLean.Wave45_5
