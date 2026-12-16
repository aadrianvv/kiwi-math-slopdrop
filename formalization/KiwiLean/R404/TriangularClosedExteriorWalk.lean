import KiwiLean.R404.TriangularCutPotential

/-! R404: from a finite origin cluster with an exposed rightmost
site, obtain an actual closed lattice walk from its right neighbor
back past the origin's coordinate line. The selected cut component
is detected by its Z/2 potential, not by an assumed external
separator or Jordan polygon. -/

noncomputable section

open Set Relation Finset Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem cutComponent_outside_walk_in_box {ω : Config} {r : ℕ}
    (hBox : originCluster ω ⊆ boxAround 0 r) {seed e : CutEdge}
    (hSeed : isCutEdge (originCluster ω) seed) (he : e ∈ cutComponent (originCluster ω) seed) :
    Walk ({x | ω x = false} ∩ boxAround 0 (r+1))
      (cutOutside (originCluster ω) seed) (cutOutside (originCluster ω) e) := by
  have hOut {d : CutEdge} (hd : isCutEdge (originCluster ω) d) :
      cutOutside (originCluster ω) d ∈ {x | ω x = false} ∩ boxAround 0 (r+1) := by
    obtain ⟨a,ha,had⟩ := cutOutside_adjacent_inside (originCluster ω) hd
    have hr : siteRadius a ≤ r := by
      have hh := hBox ha
      change siteRadius (a-0) ≤ r at hh
      rwa [sub_zero] at hh
    refine ⟨cutOutside_closed_originCluster hd,?_⟩
    change siteRadius (cutOutside (originCluster ω) d - 0) ≤ r+1
    rw [sub_zero]
    exact (adjacent_siteRadius_le had).trans (Nat.add_le_add_right hr 1)
  induction he with
  | refl => exact Walk.refl (hOut hSeed)
  | tail _ hd ih =>
    rcases cutStep_outside_adjacent_or_eq (originCluster ω) hd with h | h
    · exact h ▸ ih
    · exact ih.tail h (hOut hd.2.1)

/-- This provides the supercritical proof with an actual bounded
closed exterior path spanning a macroscopic horizontal distance.
The origin cluster itself stays in B_r, and a achieves the
rightmost possible coordinate r. -/
theorem originCluster_rightmost_closed_exterior_walk {ω : Config} {r : ℕ}
    (hBox : originCluster ω ⊆ boxAround 0 r) {a : Site}
    (ha : a ∈ originCluster ω) (hax : a.1 = (r : ℤ)) :
    ∃ b : Site, b.1 ≤ 0 ∧ Walk ({x | ω x = false} ∩ boxAround 0 (r+1)) (a.1+1,a.2) b := by
  let A := originCluster ω
  let seed := hEdge a.1 a.2
  let P := componentMark A seed
  let l := -(r : ℤ)-2
  have hB (x : Site) (hx : x ∈ A) :
      (-(r : ℤ) ≤ x.1 ∧ x.1 ≤ (r : ℤ)) ∧ (-(r : ℤ) ≤ x.2 ∧ x.2 ≤ (r : ℤ)) := by
    have h' := hBox hx
    rw [boxAround_eq_prod] at h'
    change (((0 : ℤ) - r ≤ x.1 ∧ x.1 ≤ (0 : ℤ) + r) ∧
      ((0 : ℤ) - r ≤ x.2 ∧ x.2 ≤ (0 : ℤ) + r)) at h'
    simpa only [zero_sub,zero_add] using h'
  have hSeed : isCutEdge A seed := by
    apply Or.inl
    refine ⟨ha,fun h => ?_⟩
    have h' := (hB _ h).1.2
    change a.1+1 ≤ (r : ℤ) at h'
    omega
  have hZero {e : CutEdge} (ha' : cutEdgeStart e ∉ A) (hb' : cutEdgeEnd e ∉ A) :
      P e = 0 :=
    componentMark_zero_of_not_cut A hSeed fun h => h.elim (fun h => ha' h.1) (fun h => hb' h.1)
  have hLeftH (i j : ℤ) (hi : i < l) : P (hEdge i j) = 0 := by
    apply hZero
    · intro h
      have hh := (hB _ h).1.1
      change -(r : ℤ) ≤ i at hh
      dsimp [l] at hi
      omega
    · intro h
      have hh := (hB _ h).1.1
      change -(r : ℤ) ≤ i+1 at hh
      dsimp [l] at hi
      omega
  have hLeftV (i j : ℤ) (hi : i ≤ l) : P (vEdge i j) = 0 := by
    apply hZero <;> intro h <;> have hh := (hB _ h).1.1
    all_goals change -(r : ℤ) ≤ i at hh; dsimp [l] at hi; omega
  have hRightV (j : ℤ) : P (vEdge (a.1+1) j) = 0 := by
    apply hZero <;> intro h <;> have hh := (hB _ h).1.2
    all_goals change a.1+1 ≤ (r : ℤ) at hh; omega
  have hTopH (i : ℤ) : P (hEdge i ((r : ℤ)+1)) = 0 := by
    apply hZero <;> intro h <;> have hh := (hB _ h).2.2
    all_goals change (r : ℤ)+1 ≤ (r : ℤ) at hh; omega
  have hLow := componentMark_lower_face A hSeed
  have hUp := componentMark_upper_face A hSeed
  have hTop : cutPotential P l (a.1+1,(r : ℤ)+1) = 0 :=
    Finset.sum_eq_zero (fun i _ => hTopH i)
  have hVert (y : ℤ) : cutPotential P l (a.1+1,y+1) = cutPotential P l (a.1+1,y) := by
    have h := cutPotential_vertical P l hLeftH hLeftV hLow hUp (a.1+1) y
    rwa [hRightV y,add_zero] at h
  have hRight (y : ℤ) : cutPotential P l (a.1+1,y) = 0 := by
    refine Int.inductionOn' y ((r : ℤ)+1) hTop ?_ ?_
    · intro j _ hj
      rw [hVert j,hj]
    · intro j _ hj
      have h := hVert (j-1)
      rw [sub_add_cancel,hj] at h
      exact h.symm
  have hMarkSeed : P seed = 1 := by
    unfold P componentMark
    rw [ite_eq_left (show seed ∈ cutComponent A seed from ReflTransGen.refl)]
  have hSeedPot := cutPotential_edge P l hLeftH hLeftV hLow hUp seed
  change cutPotential P l (a.1+1,a.2) = cutPotential P l a + P seed at hSeedPot
  have hAmark : cutPotential P l a ≠ 0 := by
    intro hn
    rw [hRight a.2,hn,hMarkSeed,zero_add] at hSeedPot
    exact zero_ne_one hSeedPot
  have hWalk : Walk A 0 a :=
    ((mem_originCluster_iff_walk.mp ha).restrict_of_component
      (V := A) (fun _ hz => mem_originCluster_iff_walk.mpr hz)).mono Set.inter_subset_right
  have hAll (e : CutEdge) (he₁ : cutEdgeStart e ∈ A) (he₂ : cutEdgeEnd e ∈ A) : P e = 0 :=
    componentMark_zero_of_not_cut A hSeed fun h => h.elim (fun h => h.2 he₂) (fun h => h.2 he₁)
  have hEq := cutPotential_eq_of_walk_no_marks P l hLeftH hLeftV hLow hUp hAll hWalk
  have hOrigin : cutPotential P l (0 : Site) ≠ 0 := fun h => hAmark (hEq.symm.trans h)
  have hHit : ∃ i ∈ Finset.Ico l 0, P (hEdge i 0) ≠ 0 := by
    by_contra! h
    apply hOrigin
    exact Finset.sum_eq_zero h
  obtain ⟨i,hi,hiMark⟩ := hHit
  have he : hEdge i 0 ∈ cutComponent A seed := by
    by_contra h
    apply hiMark
    unfold P componentMark
    rw [ite_eq_right h]
  let b := cutOutside A (hEdge i 0)
  have hib : i < 0 := (Finset.mem_Ico.mp hi).2
  have hb : b.1 ≤ 0 := by
    rcases cutOutside_mem_endpoints A (hEdge i 0) with h | h
    · change b = (i,0) at h
      rw [h]
      omega
    · change b = (i+1,0) at h
      rw [h]
      omega
  have hW := cutComponent_outside_walk_in_box hBox hSeed he
  have hStart : cutOutside A seed = (a.1+1,a.2) := by
    unfold cutOutside
    rw [ite_eq_left (show cutEdgeStart seed ∈ A from ha)]
    rfl
  change Walk ({x | ω x = false} ∩ boxAround 0 (r+1)) (cutOutside A seed) b at hW
  rw [hStart] at hW
  exact ⟨b,hb,hW⟩

#print axioms cutComponent_outside_walk_in_box
#print axioms originCluster_rightmost_closed_exterior_walk

end KiwiLean.R404.Triangular
