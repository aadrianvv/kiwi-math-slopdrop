module

public import KiwiLean.AuditC3Sum
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! The graph-theoretic part of the sharp equality classification. -/

@[expose] public section
namespace KiwiLean.AuditC3

open SimpleGraph

/-- A connected finite simple graph whose vertices all have degree two is a cycle. -/
theorem connected_two_regular_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : ∀ v, G.degree v = 2) :
    3 ≤ Fintype.card V ∧ Nonempty (cycleGraph (Fintype.card V) ≃g G) := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  have hn : 3 ≤ Fintype.card V := by
    have h := G.degree_lt_card_verts v
    rw [hdeg v] at h
    omega
  have hcycles : G.IsCycles := fun {w} _ => (G.ncard_neighborSet w).trans (hdeg w)
  have hne : (G.neighborSet v).Nonempty := degree_pos_iff_nonempty.mp (by simp [hdeg])
  obtain ⟨p, hp, hsupp⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (ConnectedComponent.connectedComponentMk_mem (G := G) (v := v)) hne
  have hspanning : p.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp, fun w => by
      apply p.mem_verts_toSubgraph.mp
      rw [hsupp, ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound (hconn w v)⟩
  obtain ⟨j⟩ := (cycleGraph_isContained_iff (G := G) (n := Fintype.card V) (by omega)).mpr
    ⟨v, p, hp, hspanning.length_eq⟩
  have hj : Function.Bijective j := (Fintype.bijective_iff_injective_and_card j).mpr
    ⟨j.injective, Fintype.card_fin _⟩
  have hjN (u : Fin (Fintype.card V)) : Function.Surjective (j.mapNeighborSet u) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(j.mapNeighborSet u).injective, ?_⟩).2
    rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree, hdeg]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    revert u
    rw [hk, Nat.add_comm 3 k]
    exact fun _ => cycleGraph_degree_three_le
  refine ⟨{ toEquiv := Equiv.ofBijective j hj, map_rel_iff' := ?_ }⟩ |> And.intro hn
  intro u w
  change G.Adj (j u) (j w) ↔ (cycleGraph (Fintype.card V)).Adj u w
  refine ⟨fun h => ?_, j.toHom.map_adj⟩
  obtain ⟨z, hz⟩ := hjN u ⟨j w, h⟩
  have hz' : j z.val = j w := congrArg Subtype.val hz
  exact j.injective hz' ▸ z.prop

/-- A cycle with three pendant leaves at each vertex. -/
def threeLeafCycle (n : ℕ) : SimpleGraph (Fin n ⊕ (Fin n × Fin 3)) where
  Adj x y := match x, y with
    | .inl u, .inl v => (cycleGraph n).Adj u v
    | .inl u, .inr b => u = b.1
    | .inr a, .inl v => v = a.1
    | .inr _, .inr _ => False
  symm := ⟨by
    intro x y
    cases x <;> cases y
    · exact fun h => h.symm
    · exact id
    · exact id
    · exact id⟩
  loopless := ⟨by
    intro x
    cases x
    · exact (cycleGraph n).irrefl
    · exact id⟩

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph induced by vertices of total degree at least two. -/
def core : SimpleGraph (coreVertices G) := G.induce (↑(coreVertices G) : Set V)

instance : DecidableRel (core G).Adj :=
  inferInstanceAs (DecidableRel (G.induce (↑(coreVertices G) : Set V)).Adj)

omit [DecidableEq V] in
/-- A simple path between non-leaves stays in the induced core. -/
theorem core_preconnected (hG : G.Connected) : (core G).Preconnected := by
  apply hG.preconnected.induce_of_degree_eq_one
  intro v hv
  have hlt : G.degree v < 2 := Nat.lt_of_not_ge fun h => hv ((mem_coreVertices G).mpr h)
  rw [← Set.ncard_le_one_iff_subsingleton, G.ncard_neighborSet]
  omega

omit [DecidableEq V] in
private theorem degree_eq_one_of_not_mem_core (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {v : V} (hv : v ∉ coreVertices G) : G.degree v = 1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos := hG.preconnected.degree_pos_of_nontrivial v
  have hlt : G.degree v < 2 := Nat.lt_of_not_ge fun h => hv ((mem_coreVertices G).mpr h)
  omega

omit [DecidableEq V] in
/-- Each edge incident with a leaf joins it to a core vertex when there are at least three vertices. -/
theorem no_adjacent_leaves (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} (huv : G.Adj u v) (hu : G.degree u = 1) (hv : G.degree v = 1) : False := by
  have h := (mem_coreVertices G).mp (core_of_leaf_adj G hG hn hu huv)
  omega

/-- A connected graph on at least three vertices has a nonempty core. -/
theorem core_nonempty (hG : G.Connected) (hn : 3 ≤ Fintype.card V) : (coreVertices G).Nonempty := by
  obtain ⟨v⟩ := hG.nonempty
  by_cases hv : v ∈ coreVertices G
  · exact ⟨v,hv⟩
  · obtain ⟨w,hw,_⟩ := exists_unique_parent G hG hn (degree_eq_one_of_not_mem_core G hG hn hv)
    exact ⟨w,hw.1⟩

omit [DecidableEq V] in
/-- A vertex's degree in the induced core counts precisely its core neighbors. -/
theorem degree_core (v : coreVertices G) : (core G).degree v = (coreNeighbors G v).card := by
  let e : (core G).neighborSet v ≃ (coreNeighbors G v) :=
    { toFun := fun w => ⟨w.val.val, (mem_coreNeighbors G).mpr
        ⟨w.prop, (mem_coreVertices G).mp w.val.prop⟩⟩
      invFun := fun w => ⟨⟨w.val, (mem_coreVertices G).mpr ((mem_coreNeighbors G).mp w.prop).2⟩,
        ((mem_coreNeighbors G).mp w.prop).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_coe]

/-- A connected graph with a cycle core and three leaves at each core vertex
is the cycle with three pendant leaves per vertex. -/
theorem lift_three_leaf_cycle_iso {n : ℕ} (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (e : cycleGraph n ≃g core G)
    (hleaf : ∀ v ∈ coreVertices G, (leafNeighbors G v).card = 3) :
    Nonempty (threeLeafCycle n ≃g G) := by
  classical
  let leaves (i : Fin n) : Fin 3 ≃ (leafNeighbors G (e i).val) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hleaf _ (e i).prop])).symm
  let center (i : Fin n) : V := (e i).val
  let leaf (i : Fin n) (a : Fin 3) : V := (leaves i a).val
  have hcenter (i : Fin n) : center i ∈ coreVertices G := (e i).prop
  have hleaf_mem (i : Fin n) (a : Fin 3) : leaf i a ∈ leafNeighbors G (center i) :=
    (leaves i a).prop
  have hleaf_deg (i : Fin n) (a : Fin 3) : G.degree (leaf i a) = 1 :=
    ((mem_leafNeighbors G).mp (hleaf_mem i a)).2
  have hcenter_inj : Function.Injective center := fun _ _ h => e.injective (Subtype.ext h)
  have hleaf_inj (i : Fin n) : Function.Injective (leaf i) :=
    fun _ _ h => (leaves i).injective (Subtype.ext h)
  have hcross (i j : Fin n) (a : Fin 3) : G.Adj (center i) (leaf j a) ↔ i = j := by
    have ha := ((mem_leafNeighbors G).mp (hleaf_mem j a)).1
    obtain ⟨u, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp (hleaf_deg j a)
    refine ⟨fun h => hcenter_inj ((hu _ h.symm).trans (hu _ ha.symm).symm), ?_⟩
    rintro rfl
    exact ha
  have hdiff (i j : Fin n) (a : Fin 3) : center i ≠ leaf j a := by
    intro he
    have hd := (mem_coreVertices G).mp (hcenter i)
    rw [he, hleaf_deg] at hd
    omega
  let f : Fin n ⊕ (Fin n × Fin 3) → V := Sum.elim center (fun a => leaf a.1 a.2)
  have hf_inj : Function.Injective f := by
    rintro (i|⟨i,a⟩) (j|⟨j,b⟩) hij
    · exact congrArg Sum.inl (hcenter_inj hij)
    · exact False.elim (hdiff i j b hij)
    · exact False.elim (hdiff j i a hij.symm)
    · change leaf i a = leaf j b at hij
      have ha := ((mem_leafNeighbors G).mp (hleaf_mem i a)).1
      rw [hij] at ha
      have he := (hcross i j b).mp ha
      subst j
      have hh := hleaf_inj i hij
      subst b
      rfl
  have hf_surj : Function.Surjective f := by
    intro v
    by_cases hv : v ∈ coreVertices G
    · obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
      exact ⟨Sum.inl i, congrArg Subtype.val hi⟩
    · obtain ⟨w,hw,_⟩ := exists_unique_parent G hG hn (degree_eq_one_of_not_mem_core G hG hn hv)
      obtain ⟨i,hi⟩ := e.surjective ⟨w,hw.1⟩
      have hwi : center i = w := congrArg Subtype.val hi
      have h1 : v ∈ leafNeighbors G (center i) := hwi ▸ hw.2
      obtain ⟨a,ha⟩ := (leaves i).surjective ⟨v,h1⟩
      exact ⟨Sum.inr (i,a), congrArg Subtype.val ha⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨hf_inj,hf_surj⟩, map_rel_iff' := ?_ }⟩
  rintro (i|⟨i,a⟩) (j|⟨j,b⟩)
  · exact e.map_rel_iff
  · exact hcross i j b
  · change G.Adj (leaf i a) (center j) ↔ j = i
    rw [adj_comm]
    exact hcross j i a
  · exact iff_false_intro fun hab => no_adjacent_leaves G hG hn hab (hleaf_deg i a) (hleaf_deg j b)

/-- The degree-five, three-leaf equality profile gives exactly the stated cycle
structure. Excluding core lengths three and four is a separate probability argument. -/
theorem three_leaf_cycle_of_profile (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hprofile : ∀ v ∈ coreVertices G, G.degree v = 5 ∧ (leafNeighbors G v).card = 3) :
    3 ≤ (coreVertices G).card ∧ Nonempty (threeLeafCycle (coreVertices G).card ≃g G) := by
  have : Nonempty ↥(coreVertices G) := (core_nonempty G hG hn).coe_sort
  have hcon : (core G).Connected := ⟨core_preconnected G hG⟩
  have hdeg (v : coreVertices G) : (core G).degree v = 2 := by
    rw [degree_core]
    have h := card_coreNeighbors_add_leafNeighbors G v
    have hv := hprofile v v.prop
    omega
  obtain ⟨hk, ⟨e⟩⟩ := connected_two_regular_cycle (core G) hcon hdeg
  rw [Fintype.card_coe] at hk e
  exact ⟨hk, lift_three_leaf_cycle_iso G hG hn e fun v hv => (hprofile v hv).2⟩

end Core

section CycleTests

open Finset

instance (n : ℕ) : DecidableRel (threeLeafCycle n).Adj := by
  intro x y
  cases x <;> cases y <;> unfold threeLeafCycle <;> dsimp <;> infer_instance

/-- The three leaves attached to the indexed center. -/
def cycleOwnLeaves (n : ℕ) (i : Fin (n+3)) : Finset (Fin (n+3) ⊕ (Fin (n+3) × Fin 3)) :=
  univ.map ⟨fun a => Sum.inr (i,a), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

@[simp] theorem mem_cycleOwnLeaves_inr (n : ℕ) (i j : Fin (n+3)) (a : Fin 3) :
    Sum.inr (j,a) ∈ cycleOwnLeaves n i ↔ j = i := by
  rw [cycleOwnLeaves, mem_map]
  constructor
  · rintro ⟨b, _, hb⟩
    exact congrArg Prod.fst (Sum.inr.inj hb.symm)
  · rintro rfl
    exact ⟨a, mem_univ a, rfl⟩

@[simp] theorem notMem_cycleOwnLeaves_inl (n : ℕ) (i j : Fin (n+3)) :
    Sum.inl j ∉ cycleOwnLeaves n i := by
  simp [cycleOwnLeaves]

@[simp] theorem card_cycleOwnLeaves (n : ℕ) (i : Fin (n+3)) : (cycleOwnLeaves n i).card = 3 := by
  simp [cycleOwnLeaves]

/-- Exact open neighborhood of an original cycle vertex in the leaf-adjoined graph. -/
theorem cycle_center_neighbors (n : ℕ) (i : Fin (n+3)) :
    (threeLeafCycle (n+3)).neighborFinset (.inl i) =
      insert (.inl (i-1)) (insert (.inl (i+1)) (cycleOwnLeaves n i)) := by
  ext w
  cases w with
  | inl j =>
    simp only [mem_neighborFinset, mem_insert, Sum.inl.injEq, notMem_cycleOwnLeaves_inl, or_false]
    change j ∈ (cycleGraph (n+3)).neighborSet i ↔ _
    simp [cycleGraph_neighborSet]
  | inr a =>
    obtain ⟨j,a⟩ := a
    simp only [mem_neighborFinset, mem_insert, reduceCtorEq, false_or, mem_cycleOwnLeaves_inr]
    exact eq_comm

/-- Every closed neighborhood containing the center is its own, one of its
neighboring centers', or one of its own leaves'. -/
theorem cycle_center_witnesses (n : ℕ) (i : Fin (n+3)) (c : Fin (n+3) ⊕ (Fin (n+3) × Fin 3)) :
    Sum.inl i ∈ insert c ((threeLeafCycle (n+3)).neighborFinset c) ↔
      c = .inl i ∨ c = .inl (i-1) ∨ c = .inl (i+1) ∨ c ∈ cycleOwnLeaves n i := by
  simp only [mem_insert, mem_neighborFinset]
  rw [eq_comm (a := Sum.inl i), adj_comm, ← mem_neighborFinset, cycle_center_neighbors]
  simp only [mem_insert]

/-- A leaf's closed-neighborhood test against the center compares only that leaf. -/
theorem cycle_leaf_test (n : ℕ) (i : Fin (n+3)) (a : Fin 3) :
    (insert (.inr (i,a)) ((threeLeafCycle (n+3)).neighborFinset (.inr (i,a)))).erase (.inl i) =
      {Sum.inr (i,a)} := by
  ext w
  simp only [mem_erase, mem_insert, mem_neighborFinset, mem_singleton]
  cases w <;> simp [threeLeafCycle, eq_comm]

/-- The literal competitor set at the left neighbor of a distinguished center. -/
def cycleLeftTest (n : ℕ) (i : Fin (n+3)) : Finset (Fin (n+3) ⊕ (Fin (n+3) × Fin 3)) :=
  (insert (.inl (i-1)) ((threeLeafCycle (n+3)).neighborFinset (.inl (i-1)))).erase (.inl i)

/-- The literal competitor set at the right neighbor of a distinguished center. -/
def cycleRightTest (n : ℕ) (i : Fin (n+3)) : Finset (Fin (n+3) ⊕ (Fin (n+3) × Fin 3)) :=
  (insert (.inl (i+1)) ((threeLeafCycle (n+3)).neighborFinset (.inl (i+1)))).erase (.inl i)

private theorem fin_offset_ne_zero {n k : ℕ} (hk : 0 < k) (hkn : k < n+3) :
    Fin.ofNat (n+3) k ≠ 0 := by
  intro h
  have hh := congrArg Fin.val h
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hkn, Fin.val_zero] at hh
  omega

private theorem subSteps_ne_addSteps {n : ℕ} (i a b : Fin (n+3)) (hab : a+b ≠ 0) :
    i-a ≠ i+b := by
  intro h
  have hh : i + 0 = i + (a+b) := by
    simpa [add_comm a b, add_assoc] using congrArg (· + a) h
  exact hab (add_left_cancel hh).symm

private theorem leftTest_eq (n : ℕ) (i : Fin (n+3)) : cycleLeftTest n i =
    insert (.inl (i-1)) (insert (.inl (i-(2:Fin (n+3)))) (cycleOwnLeaves n (i-1))) := by
  have h0 : (2 : Fin (n+3)) ≠ 0 := fin_offset_ne_zero (k:=2) (by omega) (by omega)
  have h₁ := subSteps_ne_addSteps i 1 0 (by simp)
  have h₂ := subSteps_ne_addSteps i 2 0 (by simpa only [add_zero] using h0)
  rw [add_zero] at h₁ h₂
  have hsub : i-1-1 = i-2 := by rw [sub_sub]; rfl
  rw [cycleLeftTest, cycle_center_neighbors, hsub, sub_add_cancel,
    erase_insert_of_ne (fun h => h₁ (Sum.inl.inj h)),
    erase_insert_of_ne (fun h => h₂ (Sum.inl.inj h)),
    erase_insert (notMem_cycleOwnLeaves_inl n (i-1) i)]

private theorem rightTest_eq (n : ℕ) (i : Fin (n+3)) : cycleRightTest n i =
    insert (.inl (i+1)) (insert (.inl (i+(2:Fin (n+3)))) (cycleOwnLeaves n (i+1))) := by
  have h0 : (2 : Fin (n+3)) ≠ 0 := fin_offset_ne_zero (k:=2) (by omega) (by omega)
  have h₁ := subSteps_ne_addSteps i 0 1 (by simp)
  have h₂ := subSteps_ne_addSteps i 0 2 (by simpa only [zero_add] using h0)
  rw [sub_zero] at h₁ h₂
  have hadd : i+1+1 = i+2 := by rw [add_assoc]; rfl
  rw [cycleRightTest, cycle_center_neighbors, add_sub_cancel_right, hadd,
    erase_insert_of_ne (fun h => h₁ (Sum.inl.inj h).symm), erase_insert]
  simp [h₂]

private theorem one_ne_two_fin (n : ℕ) : (1 : Fin (n+3)) ≠ 2 := by
  intro h
  have hh := congrArg Fin.val h
  change 1 = (Fin.ofNat (n+3) 2).val at hh
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at hh
  omega

@[simp] theorem card_cycleLeftTest (n : ℕ) (i : Fin (n+3)) : (cycleLeftTest n i).card = 5 := by
  have h₁ : i-1 ≠ i-2 := fun h => one_ne_two_fin n (sub_right_injective h)
  rw [leftTest_eq, card_insert_of_notMem (by simp [h₁]), card_insert_of_notMem (by simp), card_cycleOwnLeaves]

@[simp] theorem card_cycleRightTest (n : ℕ) (i : Fin (n+3)) : (cycleRightTest n i).card = 5 := by
  have h₁ : i+1 ≠ i+2 := fun h => one_ne_two_fin n (add_left_cancel h)
  rw [rightTest_eq, card_insert_of_notMem (by simp [h₁]), card_insert_of_notMem (by simp), card_cycleOwnLeaves]

theorem cycleLeftTest_disjoint_leaves (n : ℕ) (i : Fin (n+3)) :
    Disjoint (cycleLeftTest n i) (cycleOwnLeaves n i) := by
  rw [leftTest_eq, Finset.disjoint_left]
  rintro (w|⟨w,a⟩) hw
  · exact notMem_cycleOwnLeaves_inl n i w
  · simp only [mem_insert, reduceCtorEq, false_or, mem_cycleOwnLeaves_inr] at hw ⊢
    have hne := subSteps_ne_addSteps i 1 0 (by simp)
    rw [add_zero] at hne
    exact fun h => hne (hw.symm.trans h)

theorem cycleRightTest_disjoint_leaves (n : ℕ) (i : Fin (n+3)) :
    Disjoint (cycleRightTest n i) (cycleOwnLeaves n i) := by
  rw [rightTest_eq, Finset.disjoint_left]
  rintro (w|⟨w,a⟩) hw
  · exact notMem_cycleOwnLeaves_inl n i w
  · simp only [mem_insert, reduceCtorEq, false_or, mem_cycleOwnLeaves_inr] at hw ⊢
    have hne := subSteps_ne_addSteps i 0 1 (by simp)
    rw [sub_zero] at hne
    exact fun h => hne (h.symm.trans hw)

theorem cycleTests_disjoint (n : ℕ) (hn : 2 ≤ n) (i : Fin (n+3)) :
    Disjoint (cycleLeftTest n i) (cycleRightTest n i) := by
  have h₂ : (1+1 : Fin (n+3)) ≠ 0 := fin_offset_ne_zero (k:=2) (by omega) (by omega)
  have h₃ : (1+2 : Fin (n+3)) ≠ 0 := fin_offset_ne_zero (k:=3) (by omega) (by omega)
  have h₃' : (2+1 : Fin (n+3)) ≠ 0 :=
    add_comm (1 : Fin (n+3)) (2 : Fin (n+3)) ▸ h₃
  have h₄ : (2+2 : Fin (n+3)) ≠ 0 := fin_offset_ne_zero (k:=4) (by omega) (by omega)
  rw [leftTest_eq, rightTest_eq, Finset.disjoint_left]
  rintro (w|⟨w,a⟩) hw hw'
  · simp only [mem_insert, Sum.inl.injEq, notMem_cycleOwnLeaves_inl, or_false] at hw hw'
    rcases hw with rfl|rfl <;> rcases hw' with ht|ht
    · exact subSteps_ne_addSteps i 1 1 h₂ ht
    · exact subSteps_ne_addSteps i 1 2 h₃ ht
    · exact subSteps_ne_addSteps i 2 1 h₃' ht
    · exact subSteps_ne_addSteps i 2 2 h₄ ht
  · simp only [mem_insert, reduceCtorEq, false_or, mem_cycleOwnLeaves_inr] at hw hw'
    exact subSteps_ne_addSteps i 1 1 h₂ (hw.symm.trans hw')

/-- The two neighboring center tests share two comparisons on the triangle. -/
theorem card_union_cycleTests_three (i : Fin 3) :
    (cycleLeftTest 0 i ∪ cycleRightTest 0 i).card = 8 := by
  exact (by decide +kernel : ∀ i : Fin 3, (cycleLeftTest 0 i ∪ cycleRightTest 0 i).card = 8) i

/-- The two neighboring center tests share one comparison on the square. -/
theorem card_union_cycleTests_four (i : Fin 4) :
    (cycleLeftTest 1 i ∪ cycleRightTest 1 i).card = 9 := by
  exact (by decide +kernel : ∀ i : Fin 4, (cycleLeftTest 1 i ∪ cycleRightTest 1 i).card = 9) i

/-- Exactly the cycles of length at least five give ten distinct comparisons. -/
theorem card_union_cycleTests_eq_ten_iff (n : ℕ) (i : Fin (n+3)) :
    (cycleLeftTest n i ∪ cycleRightTest n i).card = 10 ↔ 2 ≤ n := by
  cases n with
  | zero => simp [card_union_cycleTests_three]
  | succ n =>
    cases n with
    | zero => simp [card_union_cycleTests_four]
    | succ n =>
      simp [card_union_of_disjoint (cycleTests_disjoint _ (by omega) i)]

/-- An added leaf has exactly one neighbor, its center. -/
theorem cycle_leaf_neighbors (n : ℕ) (i : Fin (n+3)) (a : Fin 3) :
    (threeLeafCycle (n+3)).neighborFinset (.inr (i,a)) = {Sum.inl i} := by
  ext w
  simp only [mem_neighborFinset, mem_singleton]
  cases w <;> simp [threeLeafCycle]

@[simp] theorem cycle_degree_leaf (n : ℕ) (i : Fin (n+3)) (a : Fin 3) :
    (threeLeafCycle (n+3)).degree (Sum.inr (i,a)) = 1 := by
  rw [← card_neighborFinset_eq_degree, cycle_leaf_neighbors, card_singleton]

@[simp] theorem cycle_degree_center (n : ℕ) (i : Fin (n+3)) :
    (threeLeafCycle (n+3)).degree (Sum.inl i) = 5 := by
  have h₂ : (1+1 : Fin (n+3)) ≠ 0 := fin_offset_ne_zero (k:=2) (by omega) (by omega)
  have h := subSteps_ne_addSteps i 1 1 h₂
  rw [← card_neighborFinset_eq_degree, cycle_center_neighbors, card_insert_of_notMem (by simp [h]),
    card_insert_of_notMem (notMem_cycleOwnLeaves_inl n i (i+1)), card_cycleOwnLeaves]

@[simp] theorem cycle_leafNeighbors_eq (n : ℕ) (i : Fin (n+3)) :
    leafNeighbors (threeLeafCycle (n+3)) (.inl i) = cycleOwnLeaves n i := by
  ext w
  rw [mem_leafNeighbors, ← mem_neighborFinset, cycle_center_neighbors]
  rcases w with w|⟨w,a⟩ <;> simp

@[simp] theorem cycle_coreNeighbors_eq (n : ℕ) (i : Fin (n+3)) :
    coreNeighbors (threeLeafCycle (n+3)) (.inl i) = {Sum.inl (i-1), Sum.inl (i+1)} := by
  ext w
  rw [mem_coreNeighbors, ← mem_neighborFinset, cycle_center_neighbors]
  rcases w with w|⟨w,a⟩ <;> simp

/-- The canonical leaf-adjoined graph is connected. -/
theorem cycle_connected (n : ℕ) : (threeLeafCycle (n+3)).Connected := by
  let j : cycleGraph (n+3) →g threeLeafCycle (n+3) := ⟨Sum.inl, fun h => h⟩
  have reach (w : Fin (n+3) ⊕ (Fin (n+3) × Fin 3)) :
      (threeLeafCycle (n+3)).Reachable (.inl 0) w := by
    rcases w with i|⟨i,a⟩
    · exact (preconnected_cycleGraph 0 i).map j
    · have h : (threeLeafCycle (n+3)).Adj (Sum.inl i) (Sum.inr (i,a)) := rfl
      exact ((preconnected_cycleGraph 0 i).map j).trans h.reachable
  have : Nonempty (Fin (n+3) ⊕ (Fin (n+3) × Fin 3)) := ⟨Sum.inl 0⟩
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩


end CycleTests

#print axioms card_union_cycleTests_eq_ten_iff
#print axioms connected_two_regular_cycle
#print axioms three_leaf_cycle_of_profile

end KiwiLean.AuditC3
