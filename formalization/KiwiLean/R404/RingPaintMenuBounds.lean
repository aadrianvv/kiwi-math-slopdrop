import KiwiLean.R404.RingChartTiles

/-! # Explicit scalar chart margin for an arbitrary finite paint menu

This file separates floor arithmetic from the large percolation imports.
Only the conformal radius and a uniform quadratic error enter. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Filter
open scoped Topology
private theorem floor_slack {R δ u : ℝ} (rp : 0 < R) (dp : 0 < δ)
    (tiny : δ < 1/10000) (low : δ ≤ u) (high : u ≤ 2*δ)
    (grid : 4/R ≤ δ^2) :
    let n := (⌊u*R⌋₊:ℝ)
    3 < n ∧ 3*(n+3) < R/1024 ∧
    u-600000000*δ^2 ≤ (n-3)/R-gaugeError paintGauge 2097152 R (n-3) ∧
    (n+3)/R+gaugeError paintGauge 2097152 R (n+3) ≤ u+600000000*δ^2 := by
  let n := (⌊u*R⌋₊:ℝ)
  let a := (n-3)/R
  let b := (n+3)/R
  have g : 4 ≤ δ^2*R := (div_le_iff₀ rp).mp grid
  have d2 : δ^2 < δ := by nlinarith only [mul_pos dp (show 0 < 1-δ by linarith)]
  have f : n ≤ u*R := Nat.floor_le (mul_nonneg (dp.le.trans low) rp.le)
  have f' : u*R < n+1 := Nat.lt_floor_add_one _
  have un : 4 < u*R := g.trans_lt (mul_lt_mul_of_pos_right (d2.trans_le low) rp)
  have np : 3 < n := by linarith
  have am : u-δ^2 ≤ a := (le_div_iff₀ rp).mpr (by nlinarith only [g,f'])
  have bm : b ≤ u+δ^2 := (div_le_iff₀ rp).mpr (by nlinarith only [g,f])
  have ap : 0 ≤ a := div_nonneg (sub_nonneg.mpr np.le) rp.le
  have ab : a ≤ b := div_le_div_of_nonneg_right (by linarith) rp.le
  have b3 : b ≤ 3*δ := by linarith only [bm,high,d2]
  have aa : a^2 ≤ (3*δ)^2 := pow_le_pow_left₀ ap (ab.trans b3) 2
  have bb : b^2 ≤ (3*δ)^2 := pow_le_pow_left₀ (ap.trans ab) b3 2
  have av : gaugeError paintGauge 2097152 R (n-3) = 56623104*a^2 := by
    change 3*2097152*(3*(n-3)/R)^2 = 56623104*((n-3)/R)^2
    ring
  have bv : gaugeError paintGauge 2097152 R (n+3) = 56623104*b^2 := by
    change 3*2097152*(3*(n+3)/R)^2 = 56623104*((n+3)/R)^2
    ring
  have br : b*R = n+3 := div_mul_cancel₀ _ rp.ne'
  have small : 3*b < 1/1024 := by linarith only [b3,tiny]
  refine ⟨np,?_,?_,?_⟩
  · have cmp := mul_lt_mul_of_pos_right small rp
    rw [mul_assoc,br] at cmp
    linarith only [cmp]
  · change _ ≤ a-_
    rw [av]
    nlinarith only [am,aa,sq_nonneg δ]
  change b+_ ≤ _
  rw [bv]
  nlinarith only [bm,bb,sq_nonneg δ]

def shoulderLevel (δ : ℝ) (k i : ℕ) : ℝ := δ+δ*(i:ℝ)/k


theorem paint_menu_bounds {k : ℕ} (kp : 0 < k) {δ : ℝ} (dp : 0 < δ)
    (fit : δ*(k:ℝ) < 1/2000000000) :
    ∀ᶠ M : ℝ in atTop, ∀ R : ℝ, M ≤ R → 0 < R → ∀ i < k,
      let a := shoulderLevel δ k i
      let b := shoulderLevel δ k (i+1)
      let n := (⌊((a+b)/2)*R⌋₊:ℝ)
      3 < n ∧ 3*(n+3)<R/1024 ∧
        a ≤ (n-3)/R-gaugeError paintGauge 2097152 R (n-3) ∧
        (n+3)/R+gaugeError paintGauge 2097152 R (n+3) ≤ b := by
  have kr : (0:ℝ) < k := by exact_mod_cast kp
  have ko : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from kp)
  have dt : δ < 1/10000 := by
    have := le_mul_of_one_le_right dp.le ko
    linarith
  filter_upwards [eventually_ge_atTop (4/δ^2)] with M grid
  intro R r rp i ik
  let a := shoulderLevel δ k i
  let b := shoulderLevel δ k (i+1)
  let u := (a+b)/2
  have al : δ ≤ a := le_add_of_nonneg_right (by positivity)
  have bh : b ≤ 2*δ := by
    have ik' : (i+1:ℝ) ≤ k := by exact_mod_cast (show i+1 ≤ k from ik)
    have inc := (div_le_iff₀ kr).mpr (mul_le_mul_of_nonneg_left ik' dp.le)
    dsimp [b,shoulderLevel]
    push_cast
    linarith only [inc]
  have gap : b-a = δ/k := by dsimp [a,b,shoulderLevel];push_cast;ring
  have gapPos : 0 < b-a := by rw [gap];positivity
  have gs : 600000000*δ^2 < (b-a)/2 := by
    rw [gap,div_div]
    apply (lt_div_iff₀ (mul_pos kr (by norm_num : (0:ℝ)<2))).mpr
    have z := mul_lt_mul_of_pos_left fit dp
    nlinarith only [z,dp]
  have d2 := sq_pos_of_pos dp
  have gv := (div_le_iff₀ d2).mp (grid.trans r)
  have actual := floor_slack rp dp dt (show δ ≤ u by dsimp [u];linarith only [al,gapPos])
    (show u ≤ 2*δ by dsimp [u];linarith only [bh,gapPos])
    ((div_le_iff₀ rp).mpr (by simpa only [mul_comm] using gv))
  obtain ⟨np,sm,lo,hi⟩ := actual
  exact ⟨np,sm,by dsimp only [u] at lo;linarith only [lo,gs],by dsimp only [u] at hi;linarith only [hi,gs]⟩

#print axioms paint_menu_bounds
end KiwiLean.R404.RingTransfer
