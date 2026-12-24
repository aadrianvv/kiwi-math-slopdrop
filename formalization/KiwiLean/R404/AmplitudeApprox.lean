import KiwiLean.R404.AmplitudeProbe

/-! # The angular tests read only fixed macroscopic annuli

The approximation is uniform in the shape of the marked domain,
its angular gaps, and all conformal radii on the comparison window. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology
open GPSLocal GPSLocal.Splice GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Fill GPSMarks
open scoped Classical
variable {N M K D T δ τ : ℝ} {Q : Quad}
variable {d ρ ε : ℝ}

def observation (ρ δ η N : ℝ) (Q : Quad) :=
  Bridge.probe (Bridge.holes (ρ*N) ⌊η*N⌋₊ {0}) (openedPivot ⌊δ*N⌋₊ Q)

def angularTest (ρ : ℝ) : Tests := fun δ η N Q =>
  observation ρ δ η N Q * (radius Q.sites/N) ^ (5/4:ℝ)

def diskMass (ρ N : ℝ) := Clock.weight (Clock.diskExit (ρ*N)) * N^(5/4:ℝ)

def reading (E : ℕ → Quad → Set Config) (ρ δ η N : ℝ) (Q : Quad) :=
  Bridge.probe (Bridge.holes (ρ*N) ⌊η*N⌋₊ {0}) (E ⌊δ*N⌋₊ Q)

def experiment (E : ℕ → Quad → Set Config) (ρ : ℝ) : Tests := fun δ η N Q =>
  reading E ρ δ η N Q * (radius Q.sites/N) ^ (5/4:ℝ)

theorem Representative.approx {E : ℕ → Quad → Set Config} (H : Representative E) (charts : DomainCharts) (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (pos : 0 < ρ) (small : ρ ≤ 1/10000) (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ N : ℝ in atTop,
      ∀ Q, Window N Q → |reading E ρ δ η N Q - price Q / Clock.weight (Clock.diskExit (ρ*N))| ≤ ε := by
  have cp : 0 < ε/4 := by positivity
  obtain ⟨b,bs,bp⟩ := ((bands_rare dp order pos (show 0 < ρ/4 by positivity)
    cp).and self_mem_nhdsWithin).exists
  filter_upwards [self_mem_nhdsWithin,bands_rare dp order pos (show 0 < b from bp) cp] with δ del rb
  filter_upwards [Bridge.annular_scale dp order charts pos (show 0 < δ from del)
    1 (half_pos ep)] with η test
  filter_upwards [bs,rb,test,eventually_ge_atTop (5/ρ),
    eventually_gt_atTop (10000:ℝ)] with N right left mix lo hi
  intro Q m
  let L := ⌊3*ρ*N⌋₊
  let s := ⌊ρ/4*N⌋₊
  let t := ⌈2*(ρ*N)⌉₊
  have np : 0 < N := by linarith
  have large : 5 ≤ ρ*N := by rw [mul_comm];exact (div_le_iff₀ pos).mp lo
  have sides : 2*(ρ*N+2) ≤ (L:ℝ) := by
    have big : 3*ρ*N < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [large,big]
  have low : (s:ℝ) ≤ ρ/4*N := Nat.floor_le (by positivity)
  have far : 2*(ρ*N) ≤ t := Nat.le_ceil _
  have top : (t:ℝ) < 2*(ρ*N)+1 := Nat.ceil_lt_add_one (by positivity)
  have room : Space Q t := by
    apply space m.1
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [top,m.2.1,hi,mul_le_mul_of_nonneg_right small np.le]
  have st : s < t := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [low,far,large])
  have inner : 2*(s:ℝ) < ρ*N := by linarith only [large,low]
  have sl : s < L := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [large,sides,low])
  have err := H.error (mul_pos pos np).le sides left.1 left.2.1 right.2.1 st inner sl far
    cp.le left.2.2 right.2.2 room
  have bridge := mix (by simp : ({0} : Finset Site).card ≤ 1) (single_sep _) (H.outside _ Q)
  unfold reading
  rw [abs_sub_comm] at bridge
  exact (abs_sub_le _ _ _).trans ((add_le_add bridge err).trans_eq (by ring))

theorem Representative.accurate {E : ℕ → Quad → Set Config} (H : Representative E) (charts : DomainCharts) (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (pos : 0 < ρ) (small : ρ ≤ 1/10000) : Accurate (diskMass ρ) (experiment E ρ) := by
  intro ε ep
  have scaledOrder := order.dilate pos
  obtain ⟨U,up,high⟩ := scaledOrder.upper
  have low := scaledOrder.lower 0 (by positivity)
  let c := ε/(U*2^(5/4:ℝ))
  have cp : 0 < c := by unfold c;positivity
  filter_upwards [H.approx charts dp order pos small cp] with δ good
  filter_upwards [good] with η test
  filter_upwards [test,high,low,eventually_gt_atTop (0:ℝ)] with N close hi lo np
  intro Q m
  let w := Clock.weight (Clock.diskExit (ρ*N))
  let p := (5/4:ℝ)
  let a := (radius Q.sites/N)^p
  have rp := radius_pos m.1
  have wp : 0 < w := pos_of_mul_pos_left lo (by positivity)
  have l : 0 < diskMass ρ N := lo
  have u : diskMass ρ N ≤ U := hi.le
  have ap : 0 < a := by unfold a;positivity
  have cap : a ≤ 2^p := rpow_le_rpow (by positivity)
    ((div_le_iff₀ np).mpr m.2.2.le) (by unfold p;positivity)
  have eq : scaled Q = diskMass ρ N * (price Q / w * a) := by
    change price Q * radius Q.sites^p = w * N^p * (price Q / w * (radius Q.sites/N)^p)
    rw [div_rpow rp.le np.le]
    field_simp
  rw [eq,← mul_sub]
  change |diskMass ρ N * (reading E ρ δ η N Q * a - price Q / w * a)| ≤ ε
  rw [← sub_mul,abs_mul,abs_of_pos l,abs_mul,abs_of_pos ap]
  apply (mul_le_mul u (mul_le_mul (close Q m) cap ap.le cp.le)
    (mul_nonneg (abs_nonneg _) ap.le) up.le).trans_eq
  change U*(ε/(U*2^p)*2^p) = ε
  field_simp

theorem approx (charts : DomainCharts) (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (pos : 0 < ρ) (small : ρ ≤ 1/10000) (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ N : ℝ in atTop,
      ∀ Q, Window N Q → |observation ρ δ η N Q - price Q / Clock.weight (Clock.diskExit (ρ*N))| ≤ ε := by
  exact opened_rep.approx charts dp order pos small ep

theorem accurate (charts : DomainCharts) (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (pos : 0 < ρ) (small : ρ ≤ 1/10000) : Accurate (diskMass ρ) (angularTest ρ) := by
  exact opened_rep.accurate charts dp order pos small

#print axioms accurate
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
