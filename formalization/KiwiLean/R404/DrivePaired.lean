import KiwiLean.R404.DriveSubsequence

/-! When the two discounts and the signals on growing compact
horizons match to vanishing tolerance, any separation from
zero gives a common continuous limiting driver for both samples
along the same subsequence. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

theorem paired {d e : ℕ → ℝ} {a b : ℕ → ℝ → ℝ} {h : ℝ} (hp : 0 < h)
    (unit : ∀ n, d n ∈ Icc (0:ℝ) 1) (far : ∀ n, h ≤ max (d n) (e n))
    (near : ∀ n, |d n-e n| ≤ 1/((n:ℝ)+1))
    (paths : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) n, |a n t-b n t| ≤ 1/((n:ℝ)+1))
    (calm : ∀ T, Calm T a) :
    ∃ (l : ℕ → ℕ) (v L : ℝ) (f : ℝ → ℝ), Tendsto l atTop atTop ∧ 0 < v ∧
      -log v < L ∧ Continuous f ∧ Tendsto (d ∘ l) atTop (𝓝 v) ∧
      Tendsto (e ∘ l) atTop (𝓝 v) ∧ TendstoUniformlyOn (a ∘ l) f atTop (Icc 0 L) ∧
      TendstoUniformlyOn (b ∘ l) f atTop (Icc 0 L) := by
  obtain ⟨v,_,r,inc,lim⟩ := isCompact_Icc.tendsto_subseq unit
  have large := inc.tendsto_atTop
  have tiny : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have dist_lim : Tendsto (fun n => dist (d n) (e n)) atTop (𝓝 0) := by
    simp_rw [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) near tiny
  have same : Tendsto (e ∘ r) atTop (𝓝 v) := lim.congr_dist (dist_lim.comp large)
  have vp : 0 < v := by
    have low := ge_of_tendsto' (lim.max same) (fun n => far (r n))
    rw [max_self] at low
    exact hp.trans_le low
  let L := max 0 (-log v + 1)
  have lp : 0 ≤ L := le_max_left _ _
  have lt : -log v < L := lt_max_of_lt_right (by linarith)
  have sub : Calm L (a ∘ r) := by
    refine ⟨fun n => (calm L).1 (r n),?_⟩
    intro w wp
    obtain ⟨δ,p,u⟩ := (calm L).2 w wp
    exact ⟨δ,p,large.eventually u⟩
  obtain ⟨s,f,high,cf,uniform⟩ := sub.extract lp
  let l := r ∘ s
  have hl : Tendsto l atTop atTop := large.comp high
  refine ⟨l,v,L,f,hl,vp,lt,cf,lim.comp high,same.comp high,uniform,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  have pos : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform _ pos,
    hl.eventually (tiny.eventually_lt_const pos),
    (tendsto_natCast_atTop_atTop.comp hl).eventually (eventually_ge_atTop L)]
    with n good fine k t ht
  have x : dist (f t) (a (l n) t) < ε/2 := good t ht
  have y : dist (a (l n) t) (b (l n) t) < ε/2 := by
    rw [Real.dist_eq]
    exact (paths (l n) t ⟨ht.1,ht.2.trans k⟩).trans_lt fine
  change dist (f t) (b (l n) t) < ε
  exact (dist_triangle _ (a (l n) t) _).trans_lt (by linarith only [x,y])

#print axioms paired

end
end KiwiLean.R404.Triangular.Drive
