module

public import KiwiLean.Wave45_5Catalogue
public import KiwiLean.Wave45_5Profiles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact induced cores and specialty losses in the three residual profiles. -/

@[expose] public section
namespace KiwiLean.Wave45_5

open Finset SimpleGraph

section Deletion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices remaining after removal of the two named exceptional vertices. -/
def residualVertices (u w : V) : Finset V := (univ.erase u).erase w

@[simp] theorem mem_residualVertices {u w x : V} :
    x ∈ residualVertices u w ↔ x ≠ u ∧ x ≠ w := by
  simp [residualVertices, and_comm]

@[simp] theorem card_residualVertices {u w : V} (huw : u ≠ w) :
    (residualVertices u w).card = Fintype.card V-2 := by
  have hw : w ∈ univ.erase u := mem_erase.mpr ⟨huw.symm,mem_univ _⟩
  rw [residualVertices, card_erase_of_mem hw, card_erase_of_mem (mem_univ u), card_univ]
  omega

/-- The graph induced by all vertices other than the two exceptional vertices. -/
def residualCore (u w : V) : SimpleGraph (residualVertices u w) :=
  G.induce (↑(residualVertices u w) : Set V)

instance (u w : V) : DecidableRel (residualCore G u w).Adj :=
  inferInstanceAs (DecidableRel (G.induce (↑(residualVertices u w) : Set V)).Adj)

private theorem incidence_inter {u w : V} (huw : u ≠ w) :
    (G.incidenceFinset u ∩ G.incidenceFinset w).card = if G.Adj u w then 1 else 0 := by
  by_cases h : G.Adj u w
  · have he : G.incidenceFinset u ∩ G.incidenceFinset w = {s(u,w)} := by
      apply Finset.coe_inj.mp
      simpa only [coe_inter, coe_incidenceFinset, coe_singleton] using
        G.incidenceSet_inter_incidenceSet_of_adj h
    simp [h,he]
  · have he : G.incidenceFinset u ∩ G.incidenceFinset w = ∅ := by
      apply Finset.coe_inj.mp
      simpa only [coe_inter, coe_incidenceFinset, coe_empty] using
        G.incidenceSet_inter_incidenceSet_of_not_adj h huw
    simp [h,he]

/-- Deleting two vertices removes exactly the union of their incident edges. -/
theorem residualCore_edge_card {u w : V} (huw : u ≠ w) :
    (residualCore G u w).edgeFinset.card =
      G.edgeFinset.card - (G.degree u + G.degree w - (if G.Adj u w then 1 else 0)) := by
  have hs : G.incidenceFinset u ∪ G.incidenceFinset w ⊆ G.edgeFinset :=
    union_subset (G.incidenceFinset_subset _) (G.incidenceFinset_subset _)
  have he : G.edgeFinset.filter (fun e => e.toFinset ⊆ residualVertices u w) =
      G.edgeFinset \ (G.incidenceFinset u ∪ G.incidenceFinset w) := by
    ext e
    have hl : e.toFinset ⊆ residualVertices u w ↔ u ∉ e ∧ w ∉ e := by
      simp only [subset_iff, Sym2.mem_toFinset, mem_residualVertices]
      constructor
      · intro h
        exact ⟨fun hu => (h hu).1 rfl, fun hw => (h hw).2 rfl⟩
      · rintro ⟨hu,hw⟩ x hx
        exact ⟨fun h => hu (h ▸ hx),fun h => hw (h ▸ hx)⟩
    rw [mem_filter, mem_sdiff, mem_union, incidenceFinset_eq_filter, incidenceFinset_eq_filter]
    simp only [mem_filter, hl]
    tauto
  have hcard := card_inter_add_card_union (G.incidenceFinset u) (G.incidenceFinset w)
  rw [incidence_inter G huw, card_incidenceFinset_eq_degree, card_incidenceFinset_eq_degree] at hcard
  have hu : (G.incidenceFinset u ∪ G.incidenceFinset w).card =
      G.degree u + G.degree w - (if G.Adj u w then 1 else 0) := by omega
  have hcore := G.card_filter_edgeFinset_toFinset_subset (residualVertices u w)
  rw [he, card_sdiff_of_subset hs, hu] at hcore
  exact hcore.symm

omit [DecidableEq V] in
private theorem leaf_parent_unique {u p x : V} (hu : G.degree u = 1)
    (hp : G.Adj u p) (hx : G.Adj u x) : x = p := by
  obtain ⟨a, _, ha⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  exact (ha x hx).trans (ha p hp).symm

/-- Adjacent leaves would constitute an entire two-vertex connected graph. -/
theorem residual_leaves_not_adjacent (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u w : V} (hu : G.degree u = 1) (hw : G.degree w = 1) : ¬G.Adj u w := by
  intro huw
  have closed {x y} (p : G.Walk x y) : x = u ∨ x = w → y = u ∨ y = w := by
    induction p with
    | nil => exact id
    | cons hadj _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (leaf_parent_unique G hu huw hadj))
      · exact ih (Or.inl (leaf_parent_unique G hw huw.symm hadj))
  have hsub : (univ : Finset V) ⊆ {u,w} := by
    intro x _
    obtain ⟨p⟩ := hG u x
    simpa using closed p (Or.inl rfl)
  have hc := card_le_card hsub
  rw [card_univ, card_insert_of_notMem (by simpa using huw.ne), card_singleton] at hc
  omega

private theorem incidence_indicator_sum (u : V) (a : ℕ) :
    (∑ e ∈ G.edgeFinset, if e ∈ G.incidenceFinset u then a else 0) = G.degree u*a := by
  rw [← sum_filter]
  have hI : G.edgeFinset.filter (fun e => e ∈ G.incidenceFinset u) = G.incidenceFinset u := by
    ext e
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨G.incidenceFinset_subset u h,h⟩⟩
  simp only [hI, sum_const, nsmul_eq_mul, card_incidenceFinset_eq_degree, Nat.cast_id]

/-- A degree-two vertex and a nonadjacent leaf contribute ten units of loss
relative to weight five on each edge, when every degree is at most five. -/
theorem specialty_loss_degreeTwo_leaf {u w : V} (hu : G.degree u = 2) (hw : G.degree w = 1)
    (hn : ¬G.Adj u w) (hd : ∀ v, G.degree v ≤ 5) :
    specialty G + 10 ≤ 5*G.edgeFinset.card := by
  have huw : u ≠ w := by intro he; rw [he,hw] at hu; omega
  let A (e : Sym2 V) : ℕ := if e ∈ G.incidenceFinset u then 3 else 0
  let B (e : Sym2 V) : ℕ := if e ∈ G.incidenceFinset w then 4 else 0
  have hpoint : ∀ e ∈ G.edgeFinset, edgeWeight G e+A e+B e ≤ 5 := by
    intro e he
    have hsep : ¬(e ∈ G.incidenceFinset u ∧ e ∈ G.incidenceFinset w) := by
      rintro ⟨h₁,h₂⟩
      exact hn (G.adj_of_mem_incidenceSet huw (mem_incidenceFinset.mp h₁) (mem_incidenceFinset.mp h₂))
    have hu' (h : e ∈ G.incidenceFinset u) : edgeWeight G e ≤ 2 := by
      obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp ((mem_incidenceFinset.mp h).2)
      change min (G.degree u) (G.degree v) ≤ 2
      exact (min_le_left ..).trans_eq hu
    have hw' (h : e ∈ G.incidenceFinset w) : edgeWeight G e ≤ 1 := by
      obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp ((mem_incidenceFinset.mp h).2)
      change min (G.degree w) (G.degree v) ≤ 1
      exact (min_le_left ..).trans_eq hw
    have h5 : edgeWeight G e ≤ 5 := e.inductionOn fun a b =>
      (min_le_left (G.degree a) (G.degree b)).trans (hd a)
    by_cases hA : e ∈ G.incidenceFinset u <;> by_cases hB : e ∈ G.incidenceFinset w
    · exact False.elim (hsep ⟨hA,hB⟩)
    · simpa only [A,B,ite_eq_left hA,ite_eq_right hB,add_zero] using Nat.add_le_add_right (hu' hA) 3
    · simpa only [A,B,ite_eq_right hA,ite_eq_left hB,add_zero] using Nat.add_le_add_right (hw' hB) 4
    · simpa only [A,B,ite_eq_right hA,ite_eq_right hB,add_zero] using h5
  have h := sum_le_sum hpoint
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h
  have hA : (∑ e ∈ G.edgeFinset, A e) = 6 := by
    rw [incidence_indicator_sum G u 3, hu]
  have hB : (∑ e ∈ G.edgeFinset, B e) = 4 := by
    rw [incidence_indicator_sum G w 4, hw]
  rw [hA,hB] at h
  unfold specialty
  omega

/-- The nonadjacent subcase of the 29-edge residual profile needs no catalogue. -/
theorem specialty_residual29_nonadjacent {u w : V} (hm : G.edgeFinset.card = 29)
    (hu : G.degree u = 2) (hw : G.degree w = 1) (hn : ¬G.Adj u w)
    (hd : ∀ v, G.degree v ≤ 5) : specialty G ≤ 135 := by
  have h := specialty_loss_degreeTwo_leaf G hu hw hn hd
  omega

/-- Restore the removed vertices at slots `0,1` without changing old labels. -/
def residualEquiv {u w : V} (huw : u ≠ w) : residualVertices u w ⊕ Fin 2 ≃ V where
  toFun := Sum.elim Subtype.val (fun i => if i=0 then u else w)
  invFun x := if hu : x=u then .inr 0 else if hw : x=w then .inr 1
    else .inl ⟨x,mem_residualVertices.mpr ⟨hu,hw⟩⟩
  left_inv := by
    rintro (x | i)
    · have hx := mem_residualVertices.mp x.prop
      simp [hx.1,hx.2]
    · fin_cases i <;> simp [huw.symm]
  right_inv := by
    intro x
    by_cases hu : x=u <;> by_cases hw : x=w <;> simp [hu,hw,huw.symm]

private theorem parent_of_first_leaf {u w : V} (hu : G.degree u=1) (hno : ¬G.Adj u w) :
    ∃ a : residualVertices u w, ∀ x : residualVertices u w, G.Adj u x ↔ x=a := by
  obtain ⟨a,ha,ha'⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  have ha₁ : a ≠ u := ha.ne.symm
  have ha₂ : a ≠ w := fun h => hno (h ▸ ha)
  refine ⟨⟨a,mem_residualVertices.mpr ⟨ha₁,ha₂⟩⟩, fun x => ?_⟩
  exact ⟨fun hx => Subtype.ext (ha' x hx), fun h => congrArg Subtype.val h ▸ ha⟩

/-- Restoring two nonadjacent leaves is precisely the catalogue's two-leaf attachment. -/
theorem residual_twoLeaves_iso {u w : V} (huw : u ≠ w)
    (hu : G.degree u=1) (hw : G.degree w=1) (hno : ¬G.Adj u w) :
    ∃ a b : residualVertices u w, Nonempty (addTwoLeaves (residualCore G u w) a b ≃g G) := by
  obtain ⟨a,ha⟩ := parent_of_first_leaf G hu hno
  obtain ⟨b',hb'⟩ := parent_of_first_leaf G hw (fun h => hno h.symm)
  have hmem : b'.val ∈ residualVertices u w := by
    obtain ⟨h₁,h₂⟩ := mem_residualVertices.mp b'.prop
    exact mem_residualVertices.mpr ⟨h₂,h₁⟩
  let b : residualVertices u w := ⟨b'.val,hmem⟩
  have hb (x : residualVertices u w) : G.Adj w x ↔ x=b := by
    obtain ⟨h₁,h₂⟩ := mem_residualVertices.mp x.prop
    let x' : residualVertices w u := ⟨x.val,mem_residualVertices.mpr ⟨h₂,h₁⟩⟩
    exact ⟨fun h => Subtype.ext (congrArg (fun z : residualVertices w u => (z : V)) ((hb' x').mp h)),
      fun h => (hb' x').mpr (Subtype.ext (congrArg (fun z : residualVertices u w => (z : V)) h))⟩
  have hnrev : ¬G.Adj w u := fun h => hno h.symm
  refine ⟨a,b,⟨{ toEquiv := residualEquiv huw, map_rel_iff' := ?_ }⟩⟩
  rintro (x|i) (y|j)
  · rfl
  · rw [addTwoLeaves_inl_inr, adj_comm]
    fin_cases j
    · simpa [residualEquiv] using ha x
    · simpa [residualEquiv] using hb x
  · rw [addTwoLeaves_inr_inl]
    fin_cases i
    · simpa [residualEquiv] using ha y
    · simpa [residualEquiv] using hb y
  · fin_cases i <;> fin_cases j <;> simp [residualEquiv,hno,hnrev]

/-- Restoring a degree-two vertex adjacent to a leaf is precisely the
catalogue's pendant path of length two. -/
theorem residual_pendantPath_iso {u w : V} (hu : G.degree u=2) (hw : G.degree w=1)
    (huw : G.Adj u w) :
    ∃ a : residualVertices u w, Nonempty (addPendantPath (residualCore G u w) a ≃g G) := by
  have hcard : ((G.neighborFinset u).erase w).card=1 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huw), card_neighborFinset_eq_degree, hu]
  obtain ⟨a,ha⟩ := card_eq_one.mp hcard
  have hamem : a ∈ (G.neighborFinset u).erase w := ha.symm ▸ mem_singleton_self _
  have hna := mem_erase.mp hamem
  let a' : residualVertices u w := ⟨a,mem_residualVertices.mpr
    ⟨((G.mem_neighborFinset _ _).mp hna.2).ne.symm,hna.1⟩⟩
  have hA (x : residualVertices u w) : G.Adj u x ↔ x=a' := by
    have hx := (mem_residualVertices.mp x.prop).2
    have hm : x.val ∈ (G.neighborFinset u).erase w ↔ G.Adj u x := by simp [hx]
    rw [← hm,ha,mem_singleton,Subtype.ext_iff]
  have hB (x : residualVertices u w) : ¬G.Adj w x :=
    fun h => (mem_residualVertices.mp x.prop).1 (leaf_parent_unique G hw huw.symm h)
  refine ⟨a',⟨{ toEquiv := residualEquiv huw.ne, map_rel_iff' := ?_ }⟩⟩
  rintro (x|i) (y|j)
  · rfl
  · rw [addPendantPath_inl_inr, adj_comm]
    fin_cases j
    · simpa [residualEquiv] using hA x
    · simp [residualEquiv,hB x]
  · rw [addPendantPath_inr_inl]
    fin_cases i
    · simpa [residualEquiv] using hA y
    · simp [residualEquiv,hB y]
  · fin_cases i <;> fin_cases j <;> simp [residualEquiv,huw,huw.symm]

/-- The 23- and 26-edge residual cores use the catalogue orders 9 and 10,
with exactly the saturated planar edge counts 21 and 24. -/
theorem residual_twoLeaves_saturated {u w : V} (hG : G.Connected)
    (hmn : (G.edgeFinset.card=23 ∧ Fintype.card V=11) ∨
      (G.edgeFinset.card=26 ∧ Fintype.card V=12))
    (huw : u ≠ w) (hu : G.degree u=1) (hw : G.degree w=1) :
    (residualCore G u w).edgeFinset.card = 3 * (residualVertices u w).card - 6 ∧
      ∃ a b : residualVertices u w, Nonempty (addTwoLeaves (residualCore G u w) a b ≃g G) := by
  have hno := residual_leaves_not_adjacent G hG (by omega) hu hw
  refine ⟨?_, residual_twoLeaves_iso G huw hu hw hno⟩
  rw [residualCore_edge_card G huw, card_residualVertices huw, hu, hw, ite_eq_right hno]
  omega

/-- The 29-edge adjacent subcase has a saturated 11-vertex core and a
pendant path, with exactly 27 edges in the core. -/
theorem residual_pendantPath_saturated {u w : V} (hm : G.edgeFinset.card=29)
    (hn : Fintype.card V=13) (hu : G.degree u=2) (hw : G.degree w=1) (huw : G.Adj u w) :
    (residualVertices u w).card = 11 ∧ (residualCore G u w).edgeFinset.card = 27 ∧
      ∃ a : residualVertices u w, Nonempty (addPendantPath (residualCore G u w) a ≃g G) := by
  refine ⟨?_,?_,residual_pendantPath_iso G hu hw huw⟩
  · rw [card_residualVertices huw.ne, hn]
  · rw [residualCore_edge_card G huw.ne, hm, hu, hw, ite_eq_left huw]

private theorem two_leaves_of_profile_count (h : (degreeProfile G).count 1 = 2) :
    ∃ u w : V, u ≠ w ∧ G.degree u=1 ∧ G.degree w=1 := by
  rw [count_degreeProfile] at h
  obtain ⟨u,w,huw,hs⟩ := card_eq_two.mp h
  have hu : u ∈ univ.filter (fun v => G.degree v=1) := by rw [hs]; simp
  have hw : w ∈ univ.filter (fun v => G.degree v=1) := by rw [hs]; simp
  exact ⟨u,w,huw,(mem_filter.mp hu).2,(mem_filter.mp hw).2⟩

omit [DecidableEq V] in
private theorem exists_degree_of_profile_count {d : ℕ} (h : 0 < (degreeProfile G).count d) :
    ∃ v : V, G.degree v=d := by
  rw [count_degreeProfile] at h
  obtain ⟨v,hv⟩ := Finset.card_pos.mp h
  exact ⟨v,(mem_filter.mp hv).2⟩

/-- The three numerical exceptions reduce to the exact attachment families in
catalogue orders 9, 10 and 11, or directly to a strict specialty upper bound. -/
theorem residualProfile_decomposition (hG : G.Connected)
    (hprofile : ResidualProfile G.edgeFinset.card (degreeProfile G)) :
    (G.edgeFinset.card=23 ∧ ∃ (u w : V) (a b : residualVertices u w),
      (residualVertices u w).card=9 ∧ (residualCore G u w).edgeFinset.card=21 ∧
      Nonempty (addTwoLeaves (residualCore G u w) a b ≃g G)) ∨
    (G.edgeFinset.card=26 ∧ ∃ (u w : V) (a b : residualVertices u w),
      (residualVertices u w).card=10 ∧ (residualCore G u w).edgeFinset.card=24 ∧
      Nonempty (addTwoLeaves (residualCore G u w) a b ≃g G)) ∨
    (G.edgeFinset.card=29 ∧ (specialty G ≤ 135 ∨ ∃ (u w : V) (a : residualVertices u w),
      (residualVertices u w).card=11 ∧ (residualCore G u w).edgeFinset.card=27 ∧
      Nonempty (addPendantPath (residualCore G u w) a ≃g G))) := by
  rcases hprofile with ⟨hm,hprof⟩ | ⟨hm,hprof⟩ | ⟨hm,hprof⟩
  · have hn : Fintype.card V=11 := by
      rw [← length_degreeProfile G,hprof]
      decide
    have hcount : (degreeProfile G).count 1=2 := by rw [hprof]; decide
    obtain ⟨u,w,huw,hu,hw⟩ := two_leaves_of_profile_count G hcount
    obtain ⟨hE,a,b,hiso⟩ := residual_twoLeaves_saturated G hG (Or.inl ⟨hm,hn⟩) huw hu hw
    have hN : (residualVertices u w).card=9 := by rw [card_residualVertices huw,hn]
    exact Or.inl ⟨hm,u,w,a,b,hN,by omega,hiso⟩
  · have hn : Fintype.card V=12 := by
      rw [← length_degreeProfile G,hprof]
      decide
    have hcount : (degreeProfile G).count 1=2 := by rw [hprof]; decide
    obtain ⟨u,w,huw,hu,hw⟩ := two_leaves_of_profile_count G hcount
    obtain ⟨hE,a,b,hiso⟩ := residual_twoLeaves_saturated G hG (Or.inr ⟨hm,hn⟩) huw hu hw
    have hN : (residualVertices u w).card=10 := by rw [card_residualVertices huw,hn]
    exact Or.inr (Or.inl ⟨hm,u,w,a,b,hN,by omega,hiso⟩)
  · have hn : Fintype.card V=13 := by
      rw [← length_degreeProfile G,hprof]
      decide
    obtain ⟨u,hu⟩ := exists_degree_of_profile_count G (d:=2) (by rw [hprof]; decide)
    obtain ⟨w,hw⟩ := exists_degree_of_profile_count G (d:=1) (by rw [hprof]; decide)
    refine Or.inr (Or.inr ⟨hm,?_⟩)
    by_cases huw : G.Adj u w
    · obtain ⟨hN,hE,a,hiso⟩ := residual_pendantPath_saturated G hm hn hu hw huw
      exact Or.inr ⟨u,w,a,hN,hE,hiso⟩
    · have hmax (v : V) : G.degree v≤5 := by
        have h := degree_mem_degreeProfile G v
        rw [hprof] at h
        simp at h
        rcases h with h | h | h <;> omega
      exact Or.inl (specialty_residual29_nonadjacent G hm hu hw huw hmax)

end Deletion

#print axioms residualProfile_decomposition
#print axioms residualCore_edge_card
#print axioms specialty_residual29_nonadjacent

end KiwiLean.Wave45_5
