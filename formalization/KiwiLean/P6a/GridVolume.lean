module

public import KiwiLean.P6a.Grid

/-! The normalized grid counts converge for every clique polytope.
Quotients and remainders bound the fine mesh by boxes indexed by any fixed
coarse mesh. The limit is the infimum of all positive-mesh counts after
normalization. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset Filter
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Mesh

/-- Cover a fine grid by boxes of side d indexed by a coarse grid. -/
theorem cover_count {P Q : Finset (V → ℕ)} {d : ℕ} (hd : 0 < d)
    (hq : ∀ z ∈ P, (fun i => z i / d) ∈ Q) :
    P.card ≤ Q.card * d^(Fintype.card V) := by
  let q (z : V → ℕ) (i : V) := z i / d
  let r (z : V → ℕ) (i : V) := z i % d
  let R := Fintype.piFinset (fun _ : V => range d)
  have hc : R.card = d^(Fintype.card V) := by simp [R,Fintype.card_piFinset]
  rw [← hc, ← card_product]
  apply card_le_card_of_injOn (fun z => (q z,r z))
  · intro z hz
    refine mem_product.mpr ⟨hq z hz, Fintype.mem_piFinset.mpr
      fun _ => mem_range.mpr (Nat.mod_lt _ hd)⟩
  · intro z _ w _ he
    obtain ⟨heq,her⟩ := Prod.mk.inj he
    funext i
    calc
      z i = d * q z i + r z i := (Nat.div_add_mod _ _).symm
      _ = w i := by rw [heq,her]; exact Nat.div_add_mod _ _

variable {n : ℕ} {c : ℕ → ℕ} {v : ℝ}

/-- The counting inequality needed to compare meshes of different scales. -/
def Cover (n : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ ⦃j k d : ℕ⦄, 0 < d → k ≤ d*j → c k ≤ c j * d^n

private theorem normalized_bound (hc : Cover n c) {j k : ℕ}
    (hj : 0 < j) (hk : 0 < k) :
    (c k:ℝ) / (k:ℝ)^n ≤
      (c j:ℝ) * (1/(j:ℝ) + 1/(k:ℝ))^n := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  let d := k/j+1
  have hkd : k ≤ d*j := by
    unfold d
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one]
    have := Nat.div_add_mod k j
    have := Nat.mod_lt k hj
    omega
  have hd : (d:ℝ)/k ≤ 1/(j:ℝ) + 1/(k:ℝ) := by
    unfold d
    rw [Nat.cast_add,Nat.cast_one,add_div]
    refine add_le_add (le_trans (div_le_div_of_nonneg_right Nat.cast_div_le hk'.le) ?_) le_rfl
    rw [div_right_comm,div_self hk'.ne']
  have hu : (c k:ℝ) ≤ (c j:ℝ) * (d:ℝ)^n := by
    exact_mod_cast hc (Nat.succ_pos _) hkd
  apply (div_le_div_of_nonneg_right hu (by positivity)).trans
  rw [mul_div_assoc,← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) (by positivity)

/-- The normalized counts tend to their infimum over positive meshes. -/
theorem tendsto_inf (hc : Cover n c) :
    let f := fun k : ℕ => (c k : ℝ) / (k:ℝ)^n
    Tendsto f atTop (𝓝 (sInf (f '' Set.Ioi 0))) := by
  intro f
  have hne : (f '' Set.Ioi 0).Nonempty := ⟨f 1,1,by simp,rfl⟩
  have hbd : BddBelow (f '' Set.Ioi 0) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,_,rfl⟩
    unfold f
    positivity
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact ha.trans_le (csInf_le hbd ⟨k,hk,rfl⟩)
  · intro b hb
    obtain ⟨_,⟨j,hj,rfl⟩,hjb⟩ := exists_lt_of_csInf_lt hne hb
    have h := (tendsto_const_nhds (x := 1/(j:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    have ht := (h.pow n).const_mul (c j:ℝ)
    rw [add_zero, div_pow, one_pow, ← mul_div_assoc, mul_one] at ht
    filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const hjb] with k hk hu
    exact (normalized_bound hc hj hk).trans_lt hu

/-- A fixed additive shift of the grid parameter does not change the limit. -/
theorem shift (htend : Tendsto (fun k : ℕ => (c k : ℝ) / (k:ℝ)^n) atTop (𝓝 v)) (L : ℕ) :
    Tendsto (fun k : ℕ => (c (k+L) : ℝ) / (k:ℝ)^n) atTop
      (𝓝 v) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (L:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have h := (htend.comp (tendsto_add_atTop_nat L)).mul (ht.pow n)
  rw [add_zero,one_pow,mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hkl : (0:ℝ) < (↑(k+L:ℕ) : ℝ) := by positivity
  simp only [Function.comp_apply]
  rw [← show ((↑(k+L:ℕ):ℝ)/k) = 1+(L:ℝ)/k by rw [Nat.cast_add,add_div,div_self hk'.ne'],
    div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_pos hkl _).ne']

/-- Sandwich inner mesh counts between the outer counts at k−n and k. -/
theorem inner_limit {b : ℕ → ℕ}
    (htend : Tendsto (fun k : ℕ => (c k : ℝ) / (k:ℝ)^n) atTop (𝓝 v))
    (hl : ∀ k, n ≤ k → c (k-n) ≤ b k) (hu : ∀ k, b k ≤ c k) :
    Tendsto (fun k : ℕ => (b k : ℝ) / (k:ℝ)^n) atTop (𝓝 v) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (n:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have h := (htend.comp (tendsto_sub_atTop_nat n)).mul (ht.pow n)
  rw [sub_zero,one_pow,mul_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h htend ?_
    (Eventually.of_forall fun k => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hu k)) (by positivity))
  filter_upwards [eventually_gt_atTop n] with k hk
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hkn : (0:ℝ) < (↑(k-n:ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  simp only [Function.comp_apply]
  rw [← show ((↑(k-n:ℕ):ℝ)/k) = 1-(n:ℝ)/k by
      rw [Nat.cast_sub hk.le,sub_div,div_self hk'.ne'],div_pow,← mul_div_assoc,
      div_mul_cancel₀ _ (pow_pos hkn n).ne']
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hl k hk.le))
    (by positivity)

end Mesh

/-- Every point of the fine grid has a coarse quotient vector and a
remainder vector whose entries are smaller than `d`. -/
theorem grid_cover_count (G : SimpleGraph V) {j k d : ℕ} (hd : 0 < d) (hk : k ≤ d*j) :
    (grid G k).card ≤ (grid G j).card * d^(Fintype.card V) := by
  apply Mesh.cover_count hd
  intro z hz
  apply mem_grid.mpr
  intro S hS
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => Nat.mul_div_le (z i) d)).trans
    ((mem_grid.mp hz S hS).trans hk)

/-- Grid volume of the nonnegative clique polytope. -/
def gridVolume (G : SimpleGraph V) : ℝ :=
  limUnder atTop (fun k : ℕ => ((grid G k).card : ℝ) / (k:ℝ)^(Fintype.card V))

private theorem grid_tendsto_inf (G : SimpleGraph V) :
    let f := fun k : ℕ => ((grid G k).card : ℝ) / (k:ℝ)^(Fintype.card V)
    Tendsto f atTop (𝓝 (sInf (f '' Set.Ioi 0))) := by
  apply Mesh.tendsto_inf
  exact fun _ _ _ hd hk => grid_cover_count G hd hk

theorem gridVolume_limit (G : SimpleGraph V) :
    Tendsto (fun k : ℕ => ((grid G k).card : ℝ) / (k:ℝ)^(Fintype.card V)) atTop
      (𝓝 (gridVolume G)) := by
  have h := grid_tendsto_inf G
  rw [gridVolume,h.limUnder_eq]
  exact h

theorem gridVolume_nonneg (G : SimpleGraph V) : 0 ≤ gridVolume G :=
  ge_of_tendsto (gridVolume_limit G) (Eventually.of_forall fun _ => by positivity)

/-- Each positive-mesh normalized count gives a volume upper bound. -/
theorem gridVolume_le_grid (G : SimpleGraph V) {j : ℕ} (hj : 0 < j) :
    gridVolume G ≤ ((grid G j).card:ℝ) / (j:ℝ)^Fintype.card V := by
  let f := fun k : ℕ => ((grid G k).card : ℝ) / (k:ℝ)^(Fintype.card V)
  have hbd : BddBelow (f '' Set.Ioi 0) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,_,rfl⟩
    unfold f
    positivity
  rw [gridVolume,(grid_tendsto_inf G).limUnder_eq]
  exact csInf_le hbd ⟨j,hj,rfl⟩

/-- A fixed additive shift of the grid parameter does not change the limit. -/
theorem gridVolume_shift (G : SimpleGraph V) (L : ℕ) :
    Tendsto (fun k : ℕ => ((grid G (k+L)).card : ℝ) / (k:ℝ)^(Fintype.card V)) atTop
      (𝓝 (gridVolume G)) := by
  exact Mesh.shift (gridVolume_limit G) L

theorem GridLower.le_volume {G : SimpleGraph V} {a : ℝ} (ha : GridLower G a) :
    a ≤ gridVolume G := by
  obtain ⟨L,hL⟩ := ha
  apply ge_of_tendsto (gridVolume_shift G L)
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (le_div_iff₀ (by positivity)).mpr (hL k)

theorem GridUpper.volume_le {G : SimpleGraph V} {b : ℝ} (hb : GridUpper G b) :
    gridVolume G ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact le_of_tendsto (gridVolume_limit G) (hb ε hε)

/-- Mesh cubes whose upper corners also satisfy all clique inequalities.
All points between the two corners satisfy those inequalities by monotonicity. -/
def gridInner (G : SimpleGraph V) (k : ℕ) : Finset (V → ℕ) := by
  classical
  exact (grid G k).filter (fun z => (fun i => z i + 1) ∈ grid G k)

theorem grid_sub_inner (G : SimpleGraph V) {k : ℕ} (hk : Fintype.card V ≤ k) :
    grid G (k-Fintype.card V) ⊆ gridInner G k := by
  classical
  intro z hz
  refine mem_filter.mpr ⟨grid_mono G (Nat.sub_le _ _) hz,mem_grid.mpr ?_⟩
  intro S hS
  have := mem_grid.mp hz S hS
  have := card_le_univ S
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  omega

/-- Inner and outer mesh cubes have the same limiting total volume. -/
theorem gridInner_limit (G : SimpleGraph V) :
    Tendsto (fun k : ℕ => ((gridInner G k).card : ℝ) / (k:ℝ)^(Fintype.card V)) atTop
      (𝓝 (gridVolume G)) := by
  exact Mesh.inner_limit (gridVolume_limit G)
    (fun _ hk => card_le_card (grid_sub_inner G hk)) (fun _ => card_le_card (filter_subset _ _))

end
end KiwiLean.P6a
