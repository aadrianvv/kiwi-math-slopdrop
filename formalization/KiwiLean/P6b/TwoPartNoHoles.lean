import KiwiLean.P6b.ColorFactor
import KiwiLean.P6b.TwoPartGap
import KiwiLean.P6b.TwoPartPressure
import KiwiLean.P6b.TwoPartBurden
import KiwiLean.P6b.ProbeZero

/-! No exceptional vertices: the positive score first bounds the
number of internal edges, then a finite family of tests pays the full
integer burden, not its continuous approximation. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

theorem internal_burden {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) {p : ℝ} (hp : density G ≤ cap p (Fintype.card V)) :
    burden p (Fintype.card V) 0 (colorPart c true).card ≤ (insideGraph G c).edgeFinset.card := by
  let n := Fintype.card V
  let m := (colorPart c false).card
  let j := (colorPart c true).card
  let k := (insideGraph G c).edgeFinset.card
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : m+j = n := pair_color_size c
  have hc := internal_pair_count G c
  rw [Fintype.sum_bool] at hc
  have hh : (j:ℝ)^2 + (m:ℝ)^2 ≤ ((orderedMiss G).card:ℝ) + 2*k := by exact_mod_cast hc
  rw [← density_scaled] at hh
  have hq : (n:ℝ)^2*cap p n = (n:ℝ)^2*p+n*(1-p) := by
    rw [cap,mul_add,sq (n:ℝ),mul_assoc (n:ℝ) (n:ℝ) ((1-p)/n),mul_div_cancel₀ _ hn.ne']
  have hr : (j:ℝ)^2+(m:ℝ)^2 ≤ (n:ℝ)^2*p+n*(1-p) + 2*k := by
    rw [← hq]
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) le_rfl)
  have he : (m:ℝ)+j = n := by exact_mod_cast hs
  change burden p n 0 j ≤ k
  rw [burden,edgeDeficit,Nat.ceil_le,Nat.zero_add,show n-j=m by omega,Nat.cast_choose_two,
    Nat.cast_mul]
  rw [← he] at hr ⊢
  linarith only [hr]

variable {p C δ ρ σ ξ : ℝ} {H : ℝ → ℝ} {V : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → Bool}

theorem no_holes (h : Near 1 H p true ρ σ G c) (P : Params 1 H p true C δ)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) w).card:ℝ) ≤ δ*Fintype.card (V j))
    (hoff : Tendsto (fun j ↦ offset p (Fintype.card (V j))
      (colorPart (c j) true).card) atTop (𝓝 0))
    (lower : Bool) (hξ : 0 < ξ) :
    ∀ᶠ j in atTop, rel 1 H p (G j) ≤ C * (exponential p 0 0 *
      reward lower p (Fintype.card (V j)) 0 (colorPart (c j) true).card) + ξ := by
  have hl : 1/2 < p := by simpa only [Nat.cast_one,one_add_one_eq_two] using P.hl
  have hu : p < 1 := by simpa using P.hu
  have hs (j : ℕ) : ∑ i, (colorPart (c j) i).card = Fintype.card (V j) :=
    color_total (c j)
  have hw : Tendsto (fun j ↦ classRatio 1 H p (c j)) atTop (𝓝 1) := by
    have hh := pair_weight_limit P.prof hl hu h.order_top
      (m := fun j i ↦ (colorPart (c j) i).card) hs hoff
    rw [mul_zero,Real.exp_zero] at hh
    exact hh
  have hσ := h.hσ
  obtain ⟨K,hK⟩ := exists_nat_gt (C/(σ/2))
  have hk : C/((K:ℝ)+1) < σ/2 := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ (half_pos hσ)).mp (hK.trans (lt_add_of_pos_right _ one_pos))
  let cost (j : ℕ) := (insideGraph (G j) (c j)).edgeFinset.card
  have htest : ∀ᶠ j in atTop, ∀ k : Fin (K+1), k.val ≤ cost j →
      rel 1 H p (G j) ≤ C/((k.val:ℝ)+1)+ξ :=
    eventually_all.mpr fun k ↦ h.edge_test P hc hw k.val ξ hξ
  filter_upwards [h.hratio,h.edge_test P hc hw K (σ/2) (half_pos hσ),
    htest,h.hcap,h.order_top.eventually (eventually_gt_atTop 0)] with j hr hj ht hp hn
  let _ : Nonempty (V j) := Fintype.card_pos_iff.mp hn
  have hlim : cost j < K := by
    by_contra! hbad
    linarith only [hj hbad,hk,hr]
  have hm := internal_burden (G j) (c j) hp
  have hn' := ht ⟨_,Nat.lt_succ_of_le (hm.trans hlim.le)⟩ hm
  rw [reward,multiplier_no_holes,exponential,Nat.cast_zero,mul_zero,mul_zero,add_zero,
    Real.exp_zero,one_mul,mul_one_div]
  exact hn'

#print axioms internal_burden
#print axioms no_holes
end
end KiwiLean.P6b.TwoPart
