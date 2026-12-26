import KiwiLean.S0009.Density
import KiwiLean.S0009.RealFilter

/-! Regularity conditions imposed on a set of arbitrarily high
probability before choosing the resolution of the walk. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

structure Ready (f L : ℝ → ℝ) (u x A : ℝ) (K : ℕ) : Prop where
  bounded : ∀ t ∈ Ico (0:ℝ) 1, |f t| ≤ (K:ℝ)-1
  cap : A*L u+2 ≤ K
  margin : x < u → x+1/(K:ℝ) ≤ u
  broad : ∀ y ∈ Icc u (u+1/(K:ℝ)), max (L u/2) (L u-1/A) ≤ L y

lemma Density.ready {f L : ℝ → ℝ} (D : Density f L) {u : ℝ} (h : ∀ y, L y ≤ L u)
    (x : ℝ) {A : ℝ} (ap : 0 < A) : ∀ᶠ K : ℕ in atTop, Ready f L u x A K := by
  obtain ⟨R,b⟩ := D.bounded
  have P := D.positive h
  have Q : max (L u/2) (L u-1/A) < L u := by
    exact max_lt (by linarith) (sub_lt_self _ (by positivity))
  obtain ⟨δ,d,g⟩ := Metric.continuousAt_iff.mp (D.cont.continuousAt (x := u))
    (L u-max (L u/2) (L u-1/A)) (by linarith)
  have T : ∀ᶠ K : ℕ in atTop, x < u → x+1/(K:ℝ) ≤ u := by
    by_cases v : x < u
    · filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (sub_pos.mpr v))] with K k
      exact fun _ => by change 1/(K:ℝ) < u-x at k;linarith
    exact Eventually.of_forall fun _ f => (v f).elim
  filter_upwards [T,tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds d),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (R+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (A*L u+2))] with K t k r a
  refine ⟨fun y e => (b y e).trans (by linarith),a,t,?_⟩
  rintro y ⟨l,m⟩
  change 1/(K:ℝ) < δ at k
  have B := g (x := y) (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)];linarith)
  rw [Real.dist_eq,abs_lt] at B
  linarith

lemma choose_resolution {δ : ℝ} (d : 0 < δ) (A : ℝ) {K : ℕ} (p : 0 < K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ 1/(K:ℝ) ∧ 2*ε*K < δ ∧
      3*ε*K < 1/(K:ℝ) ∧ ∀ᶠ n : ℕ in atTop, 0 < n ∧ A ≤ √n ∧ 1 ≤ ε*√n := by
  let ε := min 1 (min (1/(K:ℝ)) (min (δ/(3*K:ℝ)) ((1/(K:ℝ))/(4*K))))
  have E : 0 < ε := by unfold ε;positivity
  have H := le_min_iff.mp (show ε ≤ min 1
    (min (1/(K:ℝ)) (min (δ/(3*K:ℝ)) ((1/(K:ℝ))/(4*K)))) from le_rfl)
  obtain ⟨f,g⟩ := le_min_iff.mp H.2
  obtain ⟨a,b⟩ := le_min_iff.mp g
  rw [le_div_iff₀ (by positivity)] at a b
  have Y : 0 < ε*K := by positivity
  refine ⟨ε,E,H.1,f,by linarith,by linarith,?_⟩
  have S : Tendsto (fun n : ℕ => √n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,S.eventually (eventually_ge_atTop A),
    S.eventually (eventually_ge_atTop (1/ε))] with n p h k
  exact ⟨p,h,by rw [mul_comm];exact (div_le_iff₀ E).mp k⟩

end KiwiLean.S0009
