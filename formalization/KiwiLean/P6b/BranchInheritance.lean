import KiwiLean.P6b.BranchStability
import KiwiLean.P6b.DeletionShift
import KiwiLean.P6b.InducedParts

/-! P6b §§1,3. A *single* sequence of partitions is suitable for all
fixed-size deletions, with no relabeling or reselection. -/
namespace KiwiLean.P6b.Deletion
open Filter KiwiLean.P6a
open scoped Topology
noncomputable section

private theorem scale_edits {m n x y : ℝ} (hm : 0 < m) (hn : 0 < n) (hs : n ≤ 2*m)
    (hy : 0 ≤ y) (hxy : x ≤ y) : x/m^2 ≤ 4*(y/n^2) := by
  have hh : n^2 ≤ 4*m^2 := by nlinarith
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ y*n^2 := mul_le_mul_of_nonneg_right hxy (sq_nonneg _)
    _ ≤ y*(4*m^2) := mul_le_mul_of_nonneg_left hh hy
    _ = _ := by ring

variable {I : Type} {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, Fintype (W j)]
  [∀ j, DecidableEq (V j)] [∀ j, DecidableEq (W j)]

theorem induced_partition_limits
    (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) (e : ∀ j, W j ↪ V j)
    (d : ℕ) {w : I → ℝ}
    (hd : ∀ᶠ j in atTop, Fintype.card (V j) = Fintype.card (W j) + d)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (w i)))
    (he : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (Fintype.card (W j) : ℝ)) atTop atTop ∧
    (∀ i, Tendsto (fun j ↦ partMass (c j ∘ e j) i) atTop (𝓝 (w i))) ∧
    Tendsto (fun j ↦ editRate ((G j).comap (e j)) (c j ∘ e j)) atTop (𝓝 0) := by
  have hd' : ∀ᶠ j in atTop,
      (Fintype.card (V j) : ℝ) = (Fintype.card (W j) : ℝ) + d := by
    filter_upwards [hd] with j hj
    exact_mod_cast hj
  have hn' : Tendsto (fun j ↦ (Fintype.card (W j) : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [hd',hn.eventually (eventually_ge_atTop (b+d))] with j hj hk
    linarith only [hj,hk]
  refine ⟨hn',?_,?_⟩
  · intro i
    apply limit_of_shift (L := (d : ℝ)) hn (hm i)
    filter_upwards [hd,hn'.eventually (eventually_gt_atTop 0)] with j hj hk
    let _ : Nonempty (W j) := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hk)
    exact induced_partMass (e j) (c j) d hj i
  · have hlim : Tendsto (fun j ↦ 4*editRate (G j) (c j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using he.const_mul 4
    refine squeeze_zero' (Eventually.of_forall (fun _ ↦ editRate_nonneg _ _)) ?_ hlim
    filter_upwards [hd',hn'.eventually (eventually_gt_atTop (d : ℝ))] with j hj hk
    have hm' : (0 : ℝ) < Fintype.card (W j) := (Nat.cast_nonneg d).trans_lt hk
    have hv : (0 : ℝ) < Fintype.card (V j) := by rw [hj]; positivity
    exact scale_edits hm' hv (by linarith only [hj,hk]) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (induced_mismatch_le (G j) (e j) (c j)))

theorem delete_partition_limits
    (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) (u : ∀ j, V j) {w : I → ℝ}
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (w i)))
    (he : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ (Fintype.card (Rest (u j)) : ℝ)) atTop atTop ∧
    (∀ i, Tendsto (fun j ↦ partMass (fun v : Rest (u j) ↦ c j v.val) i) atTop (𝓝 (w i))) ∧
    Tendsto (fun j ↦ editRate (dropVertex (G j) (u j))
      (fun v : Rest (u j) ↦ c j v.val)) atTop (𝓝 0) := by
  let e (j : ℕ) : Rest (u j) ↪ V j := ⟨Subtype.val,Subtype.val_injective⟩
  have hd (j : ℕ) : Fintype.card (V j) = Fintype.card (Rest (u j)) + 1 := by
    let _ : Nonempty (V j) := ⟨u j⟩
    rw [rest_card,Nat.sub_add_cancel Fintype.card_pos]
  exact induced_partition_limits G c e 1 (Eventually.of_forall hd) hn hm he

#print axioms induced_partition_limits
#print axioms delete_partition_limits
end
end KiwiLean.P6b.Deletion
