import KiwiLean.R404.AmplitudeBase

/-! # Eliminating oscillation of the four-arm normalizer

The macroscopic probes only need to transfer lower bounds between
windows, with angular slack. Any persistent upward oscillation would
amplify one valid bound indefinitely on the same initial window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
variable {N M K D T δ τ : ℝ} {Q : Quad}

abbrev Tests := ℝ → ℝ → ℝ → Quad → ℝ

def Accurate (A : ℝ → ℝ) (P : Tests) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ N : ℝ in atTop,
    ∀ Q, Window N Q → |A N * P δ η N Q - scaled Q| ≤ ε

def Stable (P : Tests) :=
  ∃ᶠ τ in 𝓝[>] (0:ℝ), ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ),
    ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ K : ℝ, 0 < K →
      Supports M τ K (P δ η M) → Supports N (2*τ) K (P δ η N)

theorem cycle {A : ℝ → ℝ} {F G : Quad → ℝ} {L : ℝ} (lp : 0 < L)
    (an : 0 < A N) (am : 0 < A M) (d1 : 1 < D) (d2 : D ≤ 2) (tp : 0 < τ)
    (base : Supports N (4*τ) L scaled)
    (bounded : ∃ B : ℝ, ∀ {K : ℝ}, Supports N (4*τ) K scaled → K ≤ B)
    (forward : ∀ {K : ℝ}, 0 ≤ K → Supports N (4*τ) (D*K) scaled → Supports M (τ/2) K scaled)
    (back : ∀ K : ℝ, 0 < K → Supports M τ K G → Supports N (2*τ) K F)
    (first : ∀ Q, Window N Q → |A N * F Q - scaled Q| ≤ L*τ/4)
    (last : ∀ Q, Window M Q → |A M * G Q - scaled Q| ≤ L*τ/4) :
    A N ≤ D*A M := by
  by_contra! high
  have dp := zero_lt_one.trans d1
  let c := A N/(D*A M)
  have one : 1 < c := (one_lt_div (by positivity)).mpr high
  have improve {K : ℝ} (kl : L ≤ K) (here : Supports N (4*τ) K scaled) :
      Supports N (4*τ) (c*K) scaled := by
    have kp := lp.trans_le kl
    let x := K / D
    have xp : 0 < x := by unfold x;positivity
    have dx : D*x = K := mul_div_cancel₀ _ dp.ne'
    have xl : L ≤ 2*x := kl.trans (dx.symm.trans_le (mul_le_mul_of_nonneg_right d2 xp.le))
    have moved := forward xp.le (by rw [dx];exact here)
    have remote : Supports M τ (x/A M) G := by
      intro Q h
      rw [div_mul_eq_mul_div,div_le_iff₀ am,mul_comm (G Q)]
      linarith only [moved Q h,(abs_le.mp (last Q h)).1,mul_le_mul_of_nonneg_right xl tp.le]
    have other := back _ (div_pos xp am) remote
    have eq : c*K = A N * (x/A M) := by unfold c x;ring
    have kle : L ≤ A N * (x/A M) := by
      rw [← eq];exact kl.trans (le_mul_of_one_le_left kp.le one.le)
    intro Q h
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (other Q h) an.le,
      (abs_le.mp (first Q h)).2,mul_le_mul_of_nonneg_right kle tp.le,mul_pos lp tp]
  obtain ⟨B,cap⟩ := bounded
  have bound (n : ℕ) : Supports N (4*τ) (c^n * L) scaled := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact improve (le_mul_of_one_le_left lp.le (one_le_pow₀ one.le)) ih
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (B/L) one
  exact ((div_lt_iff₀ lp).mp h).not_ge (cap (bound n))

theorem flat (charts : DomainCharts) {A : ℝ → ℝ} {P : Tests}
    (pos : ∀ᶠ N : ℝ in atTop, 0 < A N) (app : Accurate A P) (input : Stable P)
    (d1 : 1 < D) (d2 : D ≤ 2) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop, A N ≤ D*A M := by
  obtain ⟨τ,test,go,cap,tp⟩ := (input.and_eventually ((tolerance charts d1 d2).and
    ((support_bounded charts).and self_mem_nhdsWithin))).exists
  have tp : 0 < τ := tp
  obtain ⟨L,lp,base⟩ := support_base charts tp
  obtain ⟨δ,pair,cost⟩ := (test.and_eventually (app (L*τ/4) (by positivity))).exists
  obtain ⟨η,back,price⟩ := (pair.and_eventually cost).exists
  filter_upwards [go,cap,base,back,pos,price] with N g c b h u first
  filter_upwards [g,h,pos,price] with M f r v last
  exact cycle lp u v d1 d2 tp b c f r first last

theorem limit (charts : DomainCharts) {A : ℝ → ℝ} {P : Tests}
    {d U : ℝ} (dp : 0 < d) (low : ∀ᶠ N : ℝ in atTop, d ≤ A N)
    (high : ∀ᶠ N : ℝ in atTop, A N ≤ U) (app : Accurate A P) (input : Stable P) :
    ∃ c : ℝ, 0 < c ∧ Tendsto A atTop (𝓝 c) := by
  let c := liminf A atTop
  have bd := isBoundedUnder_of_eventually_le high
  have lower : d ≤ c := le_liminf_of_le bd.isCoboundedUnder_ge low
  have cp := dp.trans_le lower
  refine ⟨c,cp,tendsto_order.mpr ⟨fun _ h =>
    eventually_lt_of_lt_liminf h (isBoundedUnder_of_eventually_ge low),?_⟩⟩
  intro b cb
  have one := (one_lt_div cp).mpr cb
  obtain ⟨D,d1,d2⟩ := exists_between (lt_min (by norm_num : (1:ℝ) < 2) one)
  obtain ⟨up,lt⟩ := lt_min_iff.mp d2
  filter_upwards [flat charts (low.mono fun _ h => dp.trans_le h) app input d1 up.le] with N h
  have pd := zero_lt_one.trans d1
  have lo : A N / D ≤ c := le_liminf_of_le bd.isCoboundedUnder_ge
    (h.mono fun _ g => (div_le_iff₀ pd).mpr (by rwa [mul_comm]))
  exact ((div_le_iff₀ pd).mp lo).trans_lt (by rw [mul_comm];exact (lt_div_iff₀ cp).mp lt)

#print axioms limit
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
