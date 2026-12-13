import KiwiLean.P6b.TriangleClique
import KiwiLean.P6b.PairSweepEquality
import KiwiLean.P6b.DeleteFiber

/-! Any actual triangle forces clique-body volume below the pair-only
equality at three edges, even with arbitrarily many isolated coordinates. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
theorem triangle_grid_projection (G : SimpleGraph V) (e : Fin 3 ↪ V)
    (he : ∀ i j, i ≠ j → G.Adj (e i) (e j)) (K : ℕ) :
    (grid G K).card ≤ (grid (⊤ : SimpleGraph (Fin 3)) K).card *
      (K+1)^(Fintype.card V-3) := by
  classical
  let T := univ.map e
  let R := {w : V // w ∉ T}
  let C := Fintype.piFinset (fun _ : R ↦ range (K+1))
  have hT : T.card = 3 := by simp [T]
  have hR : Fintype.card R = Fintype.card V-3 := by
    unfold R
    rw [Fintype.card_subtype_compl]
    simp [hT]
  have hC : C.card = (K+1)^(Fintype.card V-3) := by
    simp [C,Fintype.card_piFinset,hR]
  rw [← hC,← card_product]
  apply card_le_card_of_injOn (fun (x : V → ℕ) ↦
    ((fun i : Fin 3 ↦ x (e i)),fun w : R ↦ x w.val))
  · intro x hx
    refine mem_product.mpr ⟨?_,?_⟩
    · have hclique : G.IsClique (T : Set V) := by
        intro u hu v hv hne
        obtain ⟨i,_,rfl⟩ := mem_map.mp (show u ∈ T from hu)
        obtain ⟨j,_,rfl⟩ := mem_map.mp (show v ∈ T from hv)
        exact he i j (fun hij ↦ hne (congrArg e hij))
      have H := mem_grid.mp hx T hclique
      unfold T at H
      rw [sum_map] at H
      refine mem_grid.mpr (fun f _ ↦ ?_)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ f) (fun _ _ _ ↦ Nat.zero_le _)).trans H
    · refine Fintype.mem_piFinset.mpr fun w ↦ mem_range.mpr ?_
      apply Nat.lt_succ_of_le
      simpa using mem_grid.mp hx ({w.val} : Finset V) (by simp)
  · intro x _ y _ h
    funext w
    by_cases hw : w ∈ T
    · obtain ⟨i,_,rfl⟩ := mem_map.mp hw
      exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrArg Prod.snd h) (⟨w,hw⟩ : R)

theorem clique_volume_le_of_triangle (G : SimpleGraph V) (e : Fin 3 ↪ V)
    (he : ∀ i j, i ≠ j → G.Adj (e i) (e j)) :
    gridVolume G ≤ 1/6 := by
  have hn : 3 ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective e e.injective
  let r := Fintype.card V-3
  have hr : r+3 = Fintype.card V := by omega
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)).pow r
  simp only [add_zero,one_pow] at ht
  have H := (gridVolume_limit (⊤ : SimpleGraph (Fin 3))).mul ht
  simp only [Fintype.card_fin,mul_one] at H
  refine (le_of_tendsto_of_tendsto (gridVolume_limit G) H ?_).trans triangle_clique_volume
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hk : (K:ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have HN : ((grid G K).card:ℝ) ≤
      ((grid (⊤ : SimpleGraph (Fin 3)) K).card:ℝ)*((K:ℝ)+1)^r := by
    exact_mod_cast triangle_grid_projection G e he K
  rw [← hr,pow_add]
  refine (div_le_div_of_nonneg_right HN (by positivity)).trans_eq ?_
  have h : (1:ℝ)+1/K = ((K:ℝ)+1)/K := by field_simp
  rw [h, div_pow]
  ring

#print axioms clique_volume_le_of_triangle
end
end KiwiLean.P6b
