import KiwiLean.R404.MixMarks

/-! # Annular approximation simultaneously for every remote finite test -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open KiwiLean.R398.Arm
open scoped Classical
variable {E F : Set Config} {S V : Set Site} {R ε : ℝ} {s r : ℕ}
open scoped Topology
open KiwiLean.R398.Arm.Transform.Stop.Peel

theorem Outside.mono {A : Finset Site} (e : Outside A r E) (sr : s ≤ r) : Outside A s E := by
  obtain ⟨U,fin,read,out⟩ := e
  exact ⟨U,fin,read,fun i hi x hx => (out i hi x hx).imp_right (sr.trans_lt ·)⟩

theorem disk_mass_pos {d ρ : ℝ} (dp : 0 < d)
    (order : PowerOrder (fun R => Clock.weight (diskExit R)) d) (pos : 0 < ρ) :
    ∀ᶠ R : ℝ in atTop, ∀ {A : Finset Site}, Spaced A (2*⌊3*ρ*R⌋₊+1) →
      2*(ρ*R+2) ≤ (↑⌊3*ρ*R⌋₊:ℝ) ∧ 0 < mass (exits (ρ*R) A) := by
  have large := order.lower 0 dp
  have lim : Tendsto (fun R : ℝ => ρ*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos pos).mpr tendsto_id
  filter_upwards [lim.eventually large,lim.eventually (eventually_ge_atTop (5:ℝ))] with R lo big
  intro A sep
  have rp : 0 ≤ ρ*R := by linarith
  have size : 2*(ρ*R+2) ≤ (↑⌊3*ρ*R⌋₊:ℝ) := by
    linarith only [big,Nat.lt_floor_add_one (3*ρ*R)]
  have price := exits_price rp size A sep
  exact ⟨size,lt_of_lt_of_eq (pow_pos (pos_of_mul_pos_left lo (Real.rpow_nonneg rp _)) _) price.symm⟩

theorem annular_scale {d ρ δ : ℝ} (dp : 0 < d)
    (order : PowerOrder (fun R => Clock.weight (diskExit R)) d)
    (charts : DomainCharts) (pos : 0 < ρ) (del : 0 < δ) (k : ℕ) (ep : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ R : ℝ in atTop, ∀ {A : Finset Site}, A.card ≤ k →
      Spaced A (2*⌊3*ρ*R⌋₊+1) → ∀ {E : Set Config}, Outside A ⌊δ*R⌋₊ E →
      |probe (exits (ρ*R) A) E - probe (holes (ρ*R) ⌊η*R⌋₊ A) E| ≤ ε := by
  let c := ε/(k+1:ℝ)
  have cp : 0 < c := by unfold c;positivity
  obtain ⟨D,pd,mix⟩ := disk_mixing dp order charts cp
  have p : 0 < (D:ℝ) := by positivity
  have width : 0 < min δ (ρ/8) / D := by positivity
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds width).filter_mono nhdsWithin_le_nhds] with η hp tiny
  have up : 0 < η := hp
  have lim : Tendsto (fun R : ℝ => ⌊η*R⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_const_mul_atTop_of_pos up).mpr tendsto_id)
  filter_upwards [lim.eventually mix,disk_mass_pos dp order pos,
    eventually_gt_atTop (0:ℝ),eventually_ge_atTop (24/ρ)] with R test ready rp big
  intro A card sep E e
  have large : 24 ≤ ρ*R := by rw [mul_comm];exact (div_le_iff₀ pos).mp big
  obtain ⟨size,price⟩ := ready sep
  have small : (↑(D*⌊η*R⌋₊):ℝ) ≤ min δ (ρ/8)*R := by
    rw [Nat.cast_mul]
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ η*R)) p.le).trans
    rw [← mul_assoc,mul_comm (D:ℝ)]
    exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ p).mp tiny).le rp.le
  let t := ⌊ρ/4*R⌋₊
  have bd : (t:ℝ) ≤ ρ/4*R := Nat.floor_le (by positivity)
  have lo : ρ/4*R < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have lt : D*⌊η*R⌋₊ < t := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    linarith only [small,lo,large,mul_le_mul_of_nonneg_right (min_le_right δ (ρ/8)) rp.le]
  have ok {G} (rem : Remote (D*⌊η*R⌋₊) G) := test (ρ*R) t (by linarith only [bd,large]) (by linarith only [lo,large]) lt rem
  have le : D*⌊η*R⌋₊ ≤ ⌊δ*R⌋₊ :=
    Nat.le_floor (small.trans (mul_le_mul_of_nonneg_right (min_le_left ..) rp.le))
  apply (replace_all (mul_pos pos rp).le size sep price (e.mono le) @ok).trans
  apply (mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ k+1 by
    have := Nat.cast_le (α:=ℝ) |>.mpr card;linarith) cp.le).trans
  exact (mul_div_cancel₀ _ (by positivity : (k+1:ℝ) ≠ 0)).le

#print axioms annular_scale
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
