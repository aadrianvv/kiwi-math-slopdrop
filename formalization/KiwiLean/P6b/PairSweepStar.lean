import KiwiLean.P6b.PairSweepTheorem

/-! The volume bound is sharp for a pure star: mirror the central
coordinate and count maximum-coordinate events in the cube. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def meshCube (K : ℕ) : Finset (V → ℕ) := Fintype.piFinset (fun _ : V ↦ range (K+1))

open Classical in
private def maxFace (K : ℕ) (i : V) : Finset (V → ℕ) :=
  (meshCube K).filter (fun x ↦ ∀ j, x j ≤ x i)

private theorem faces_equal (K : ℕ) (i j : V) :
    (maxFace K i).card = (maxFace K j).card := by
  classical
  apply le_antisymm <;> (apply card_le_card_of_injOn (fun x v ↦ x (Equiv.swap i j v)))
  · intro x hx
    obtain ⟨hb,hm⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ ↦ Fintype.mem_piFinset.mp hb _),?_⟩
    intro w
    change x (Equiv.swap i j w) ≤ x (Equiv.swap i j j)
    rw [Equiv.swap_apply_right]
    exact hm _
  · intro x _ y _ h
    funext w
    simpa using congrFun h (Equiv.swap i j w)
  · intro x hx
    obtain ⟨hb,hm⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ ↦ Fintype.mem_piFinset.mp hb _),?_⟩
    intro w
    change x (Equiv.swap i j w) ≤ x (Equiv.swap i j i)
    rw [Equiv.swap_apply_left]
    exact hm _
  · intro x _ y _ h
    funext w
    simpa using congrFun h (Equiv.swap i j w)

private theorem cover_faces (K : ℕ) (i : V) :
    (K+1)^(Fintype.card V) ≤ Fintype.card V * (maxFace K i).card := by
  classical
  have H : meshCube K ⊆ univ.biUnion (maxFace K : V → _) := by
    intro x hx
    obtain ⟨j,hj,hmax⟩ := exists_max_image (univ : Finset V) x ⟨i,mem_univ i⟩
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,fun v ↦ hmax v (mem_univ v)⟩⟩
  have hb : (meshCube K : Finset (V → ℕ)).card = (K+1)^(Fintype.card V) := by
    simp [meshCube,Fintype.card_piFinset]
  rw [← hb]
  refine ((card_le_card H).trans card_biUnion_le).trans_eq ?_
  simp only [show ∀ j : V, (maxFace K j).card = (maxFace K i).card from
    fun j ↦ faces_equal K j i,sum_const,card_univ,nsmul_eq_mul]
  rfl

theorem pairGrid_star_lower (G : SimpleGraph V) (i : V)
    (hi : ∀ a b, G.Adj a b → a=i ∨ b=i) (K : ℕ) :
    (K+1)^(Fintype.card V) ≤ Fintype.card V * (pairGrid G K).card := by
  classical
  have hC : (maxFace K i).card ≤ (pairGrid G K).card := by
    apply card_le_card_of_injOn (fun x v ↦ if v=i then K-x v else x v)
    · intro x hx
      obtain ⟨hb,hm⟩ := mem_filter.mp hx
      have hh (v : V) : x v ≤ K := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hb v))
      apply mem_pairGrid.mpr
      refine ⟨fun v ↦ ?_,fun a b hab ↦ ?_⟩
      · by_cases h : v=i
        · simp only [ite_eq_left h]; omega
        · simpa only [ite_eq_right h] using hh v
      · rcases hi a b hab with rfl|rfl
        · simp [hab.ne.symm]
          have := hm b
          have := hh a
          omega
        · simp [hab.ne]
          have := hm a
          have := hh b
          omega
    · intro x hx y hy he
      funext v
      have h := congrFun he v
      by_cases hv : v=i
      · simp only [ite_eq_left hv] at h
        have h₁ := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 v)
        have h₂ := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hy).1 v)
        omega
      · simpa only [ite_eq_right hv] using h
  exact (cover_faces K i).trans (Nat.mul_le_mul_left _ hC)

theorem pairVolume_star_lower (G : SimpleGraph V) (i : V)
    (hi : ∀ a b, G.Adj a b → a=i ∨ b=i) :
    1/(Fintype.card V:ℝ) ≤ pairVolume G := by
  have hn : 0 < (Fintype.card V:ℝ) := by
    have := Fintype.card_pos (α := V) (h := ⟨i⟩)
    positivity
  apply (div_le_iff₀ hn).mpr
  rw [mul_comm]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ((pairVolume_tendsto G).const_mul _) ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hK) _)).mpr
  rw [one_mul]
  have H : ((K:ℝ)+1)^(Fintype.card V) ≤
      (Fintype.card V:ℝ)*(pairGrid G K).card := by exact_mod_cast pairGrid_star_lower G i hi K
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans H

/-- A star with no isolated leaves attains the upper bound. -/
theorem pairVolume_star (G : SimpleGraph V) [DecidableRel G.Adj] (i : V)
    (hi : ∀ a b, G.Adj a b → a=i ∨ b=i)
    (hall : ∀ j ≠ i, G.Adj i j) :
    pairVolume G = 1 / ((G.edgeFinset.card:ℝ)+1) := by
  classical
  have he : G.edgeFinset = G.incidenceFinset i := by
    refine le_antisymm ?_ (G.incidenceFinset_subset i)
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro h
      have ha : G.Adj a b := G.mem_edgeFinset.mp h
      refine G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp h,Sym2.mem_iff.mpr ?_⟩
      rcases hi a b ha with h|h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have hN : G.neighborFinset i = univ.erase i := by
    ext j
    rw [G.mem_neighborFinset,mem_erase]
    exact ⟨fun h ↦ ⟨h.ne.symm,mem_univ _⟩,fun h ↦ hall _ h.1⟩
  have hc : G.edgeFinset.card+1 = Fintype.card V := by
    rw [he,G.card_incidenceFinset_eq_degree,← G.card_neighborFinset_eq_degree,
      hN,card_erase_of_mem (mem_univ i),card_univ]
    have := Fintype.card_pos (α := V) (h := ⟨i⟩)
    omega
  have hcR : (G.edgeFinset.card:ℝ)+1 = Fintype.card V := by exact_mod_cast hc
  refine le_antisymm (pairVolume_bound G) ?_
  rw [hcR]
  exact pairVolume_star_lower G i hi

#print axioms pairVolume_star
#print axioms pairVolume_star_lower
end
end KiwiLean.P6b
