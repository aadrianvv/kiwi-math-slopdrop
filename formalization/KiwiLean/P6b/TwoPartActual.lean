import KiwiLean.P6b.TwoPartReciprocal
import KiwiLean.P6b.TwoPartLengths
import KiwiLean.P6b.TwoPartSeparated

/-! The two-part reciprocal estimate for actual finite posets. There
is no cut, orientation, segment or placement hypothesis: the comparison
budget itself supplies the rounded burden and sparsity supplies the
orientation. The isolate count can vary arbitrarily. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset Filter Topology
open scoped Classical
noncomputable section

def threshold (b : ℝ) (n : ℕ) := ⌊b/8*(n:ℝ)⌋₊
def middle (n : ℕ) := ⌊(1/2:ℝ)*n⌋₊

theorem middle_le (n : ℕ) : middle n ≤ n := by
  have H : (middle n:ℝ) ≤ n :=
    (Nat.floor_le (show 0 ≤ (1/2:ℝ)*n by positivity)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg n) (by norm_num))
  exact_mod_cast H

theorem shuffle_near {b ε : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (H : ℕ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ L : ℕ, ∀ n j : ℕ, L ≤ n → 2 ≤ j → j ≤ n →
      |(j:ℝ)/n-b| ≤ δ → ShuffleLower n j (middle n) (threshold b n) H b ε := by
  by_contra hbad
  push Not at hbad
  let d := fun i : ℕ ↦ 1/((i:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose N J hsize hj hfit hmass hfail using fun i : ℕ ↦
    hbad (d i) (by unfold d; positivity) i
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono hsize tendsto_id
  have hn' : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hs : Tendsto (fun i ↦ (J i:ℝ)/N i) atTop (𝓝 b) := by
    refine Metric.tendsto_nhds.mpr fun ε' hε' ↦ ?_
    filter_upwards [hd.eventually_lt_const hε'] with n he
    rw [Real.dist_eq]
    exact (hmass n).trans_lt he
  have hk : Tendsto (fun i ↦ (middle (N i):ℝ)/N i) atTop (𝓝 (1/2)) :=
    (tendsto_nat_floor_mul_div_atTop (show (0:ℝ) ≤ 1/2 by norm_num)).comp hn'
  have ht : Tendsto (fun i ↦ (threshold b (N i):ℝ)/N i) atTop (𝓝 (b/8)) :=
    (tendsto_nat_floor_mul_div_atTop (show 0 ≤ b/8 by positivity)).comp hn'
  have hh := shuffle_lower_eventual hb le_rfl (by linarith) hn hs hk ht
    (Eventually.of_forall fun i ↦ ⟨hj i,hfit i⟩)
    (Eventually.of_forall fun i ↦ middle_le (N i)) (by linarith) (by linarith) H hε
  obtain ⟨i,hi⟩ := hh.exists
  exact hfail i hi

theorem reciprocal_actual {b τ : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2)
    (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃ δ > 0, ∃ L : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V] [Nonempty V]
      {m j q : ℕ} (e : Core m j ⊕ Fin q ≃ V) (p : ℝ),
      let D := threshold b (m+j)
      L ≤ m+j → 2 ≤ j → |(j:ℝ)/(m+j:ℕ)-b| ≤ δ →
      SparseChains e D → StrictMono (returned e) →
      (∀ i, (univ.filter (fun x ↦ ¬baseMap e x < returned e i ∧
        ¬returned e i < baseMap e x)).card ≤ D) →
      (comparisons V:ℝ) ≤ p*((Fintype.card V).choose 2:ℝ) →
      (1-τ)*series b (burden p (Fintype.card V) q j) ≤ (extensions V:ℝ)*coreFraction m j := by
  obtain ⟨H,hH⟩ := series_truncate hb.le (show b < 1 by linarith) (half_pos hτ)
    (by linarith)
  obtain ⟨δ,hδ,L,hL⟩ := shuffle_near hb hb' H (half_pos hτ)
  refine ⟨min δ (b/2),lt_min hδ (half_pos hb),max L (H+1),?_⟩
  intro V _ _ _ _ m j q e p D hn hj hm hc hi he hcomp
  have hsize := (max_le_iff.mp hn).1
  have hlt : H < m+j := (max_le_iff.mp hn).2
  have hsh := hL _ j hsize hj (Nat.le_add_left _ _) (hm.trans (min_le_left _ _))
  have hs : Separated e := by
    have hpos : 0 < ((m+j:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have hnet := abs_le.mp (hm.trans (min_le_right _ _))
    have ht : (D:ℝ) ≤ b/8*(m+j:ℕ) := Nat.floor_le (by positivity)
    have hl := (le_div_iff₀ hpos).mp
      (show b-b/2 ≤ (j:ℝ)/(m+j:ℕ) by linarith)
    have hu := (div_le_iff₀ hpos).mp
      (show (j:ℝ)/(m+j:ℕ) ≤ b+b/2 by linarith)
    have hp := mul_pos hb hpos
    have hh := mul_le_mul_of_nonneg_right hb' hpos.le
    push_cast at ht hl hu hp hh
    apply separated_of_sparse e hc _ _ he
    · exact_mod_cast (show 2*(D:ℝ)+D < m by linarith)
    · exact_mod_cast (show 2*(D:ℝ)+D < j by linarith)
  let h := burden p (Fintype.card V) q j
  have hh : h ≤ ∑ z, lengthAt e z := segment_burden e hc hi hcomp
  have hc' := placement_lower e hc hi hs hlt (middle_le _) hh hb.le
    (by linarith) (by linarith) hsh
  rw [coreFraction_eq]
  have heq : (m+j).choose m = (m+j).choose j := by
    simpa only [Nat.add_sub_cancel] using Nat.choose_symm (show j ≤ m+j by omega)
  rw [heq,mul_one_div]
  refine le_trans ?_ hc'
  have hn' : 0 ≤ series b h := sum_nonneg fun _ _ ↦ pow_nonneg hb.le _
  have hx : 1-τ ≤ (1-τ/2)*(1-τ/2) := by nlinarith [sq_nonneg τ]
  refine (mul_le_mul_of_nonneg_right hx hn').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hH h) (by linarith)

#print axioms reciprocal_actual
end
end KiwiLean.P6b.TwoPart
