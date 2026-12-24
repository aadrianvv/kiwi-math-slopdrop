import KiwiLean.P6b.PairSweepRecursion
import KiwiLean.P6b.PairSweepPower

/-! The integer pair mesh has a limit, with an exact factor for isolated vertices. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem pairCover (G : SimpleGraph V) :
    Mesh.Cover (Fintype.card V) (fun K ↦ (pairGrid G K).card) := by
  intro j k d hd hk
  apply Mesh.cover_count hd
  intro x hx
  have H := mem_pairGrid.mp hx
  refine mem_pairGrid.mpr ⟨fun i ↦ ?_,fun i w hiw ↦ ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hd
    exact (Nat.mul_div_le (x i) d).trans (le_trans (H.1 i) hk)
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_add]
    exact (add_le_add (Nat.mul_div_le (x i) d) (Nat.mul_div_le (x w) d)).trans
      ((H.2 i w hiw).trans hk)

def pairVolume (G : SimpleGraph V) : ℝ :=
  sInf ((fun K : ℕ ↦ ((pairGrid G K).card : ℝ) / (K:ℝ)^(Fintype.card V)) '' Set.Ioi 0)

theorem pairVolume_tendsto (G : SimpleGraph V) :
    Tendsto (fun K : ℕ ↦ ((pairGrid G K).card : ℝ) / (K:ℝ)^(Fintype.card V))
      atTop (𝓝 (pairVolume G)) :=
  Mesh.tendsto_inf (pairCover G)

theorem pairVolume_nonneg (G : SimpleGraph V) : 0 ≤ pairVolume G :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (pairVolume_tendsto G)
    (fun _ ↦ by positivity)

theorem pairGrid_isolate (G : SimpleGraph V) (K : ℕ) (i : V)
    (hi : ∀ j, ¬ G.Adj i j) :
    (pairGrid G K).card = (pairGrid (dropVertex G i) K).card*(K+1) := by
  classical
  rw [← card_range (K+1), ← card_product]
  apply le_antisymm
  · apply card_le_card_of_injOn (fun x ↦ (restrictLabel i x,x i))
    · intro x hx
      have H := mem_pairGrid.mp hx
      refine mem_product.mpr ⟨mem_pairGrid.mpr ⟨fun j ↦ H.1 j.val,
        fun j w hjw ↦ H.2 j.val w.val hjw⟩, mem_range.mpr (Nat.lt_succ_of_le (H.1 i))⟩
    · intro x _ y _ he
      exact restrictLabel_injective i he
  · apply card_le_card_of_injOn (fun z i' ↦ if h : i' = i then z.2
      else z.1 ⟨i',h⟩)
    · intro z hz
      have hz := mem_product.mp hz
      have H := mem_pairGrid.mp hz.1
      refine mem_pairGrid.mpr ⟨fun j ↦ ?_,fun j w hjw ↦ ?_⟩
      · by_cases h : j=i
        · simp only [dite_eq_left h]
          exact Nat.le_of_lt_succ (mem_range.mp hz.2)
        · simp only [dite_eq_right h]
          exact H.1 _
      · have hj : j ≠ i := fun h ↦ hi w (h ▸ hjw)
        have hw : w ≠ i := fun h ↦ hi j (h ▸ hjw.symm)
        simp only [dite_eq_right hj,dite_eq_right hw]
        exact H.2 ⟨j,hj⟩ ⟨w,hw⟩ hjw
    · intro x _ y _ hxy
      apply Prod.ext
      · funext j
        have h := congrFun hxy j.val
        simpa only [dite_eq_right j.property] using h
      · have h := congrFun hxy i
        simpa using h

theorem pairVolume_isolate (G : SimpleGraph V) (i : V) (hi : ∀ j, ¬ G.Adj i j) :
    pairVolume G = pairVolume (dropVertex G i) := by
  classical
  have hcard : Fintype.card (Remaining i)+1 = Fintype.card V := by
    unfold Remaining
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have := Fintype.card_pos (α := V) (h := ⟨i⟩)
    omega
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  have H := (pairVolume_tendsto (dropVertex G i)).mul h1
  rw [mul_one] at H
  apply tendsto_nhds_unique (pairVolume_tendsto G) (H.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with K hK
  rw [pairGrid_isolate G K i hi, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hcard, pow_succ]
  have hKn : (K:ℝ) ≠ 0 := by positivity
  field_simp
  rfl

#print axioms pairVolume_isolate
end
end KiwiLean.P6b
