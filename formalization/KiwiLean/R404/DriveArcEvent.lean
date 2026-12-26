import KiwiLean.R404.DriveArcMean
import KiwiLean.R404.DriveArcTransfer

/-! Joint convergence of physical events detected with arbitrarily small
error by bounded variable tests in the corresponding restricted regions. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {ι : Type} [Fintype ι] [Nonempty ι]

structure Detects {U : ℕ → Set Site} {D : ∀ n, Pointed (U n)}
    (M : ∀ n, Mark (D n)) (E : ℕ → Set Config) : Prop where
  measured : ∀ n, MeasurableSet (E n)
  reliable : ∀ h : ℝ, 0 < h → ∃ G H, VariableTest H G ∧
    ∀ᶠ n in atTop, ∃ B : Set Config, MeasurableSet B ∧ (crit).real B ≤ h ∧
      ∀ ω ∉ B, H n ((D n).relative '' tileRegion ((M n).body ω)) =
        (E n).indicator (fun _ => (1:ℝ)) ω

theorem Detects.along {U : ℕ → Set Site} {D : ∀ n, Pointed (U n)}
    {M : ∀ n, Mark (D n)} {E : ℕ → Set Config} (detect : Detects M E)
    {j : ℕ → ℕ} (big : Tendsto j atTop atTop) :
    Detects (U:=U ∘ j) (D:=fun n => D (j n)) (fun n => M (j n)) (E ∘ j) := by
  refine ⟨fun _ => detect.measured _,?_⟩
  intro h hp
  obtain ⟨G,H,g,lim⟩ := detect.reliable _ hp
  exact ⟨G,H ∘ j,⟨fun _ => g.unit _,fun _ hi => g.kernel _ (big.comp hi)⟩,big.eventually lim⟩

theorem events_large :
    ∃ R : ℝ, ∀ U : ℕ → Set Site, (∀ n, Domain (U n)) → (∀ n, R ≤ radius (U n)) →
      Tendsto (fun n => radius (U n)) atTop atTop → ∀ D : ∀ n, Pointed (U n),
      ∀ M : ∀ n, ι → Mark (D n), ∀ w : ι → ℝ,
      (∀ i, Tendsto (fun n => (M n i).width) atTop (𝓝 (w i))) →
      ∀ E : ℕ → ι → Set Config, (∀ i, Detects (fun n => M n i) (fun n => E n i)) →
      ∃ L, Tendsto (fun n => (crit).real (⋂ i, E n i)) atTop (𝓝 L) := by
  obtain ⟨q,p,K,C,R,qp,pp,lt,ak,cp,build⟩ := simultaneous ι
  refine ⟨R,?_⟩
  intro U dom big large D M w widths E detect
  choose P ctl eq seeds using fun n => build _ (dom n) (big n) (D n) (M n)
  choose T wd body using seeds
  apply Readable.masses (P:=P) dom large qp (by norm_num) (fun n i => (detect i).measured n)
  intro i
  have init : Tendsto (fun n => ((T n i).mark (P n).first).angle) atTop (𝓝 (2*π-w i)) := by
    simp_rw [Mark.angle,wd]
    exact (widths i).const_sub _
  refine Readable.transfer (fun _ => measurable_const.indicator ((detect i).measured _)) ?_ ?_
  · intro n ω
    by_cases hw : ω ∈ E n i <;> simp [hw]
  intro h hp
  obtain ⟨G,H,g,lim⟩ := (detect i).reliable _ hp
  refine ⟨_,readable P (fun n => T n i) dom ctl large qp (ringExponent_pos pp lt) ak cp init g,?_⟩
  filter_upwards [lim] with n ok
  simp only [TrackArc.actual,eq n,body n]
  exact ok

theorem events {U : ℕ → Set Site} (dom : ∀ n, Domain (U n))
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    {D : ∀ n, Pointed (U n)} (M : ∀ n, ι → Mark (D n))
    {w : ι → ℝ} (widths : ∀ i, Tendsto (fun n => (M n i).width) atTop (𝓝 (w i)))
    {E : ℕ → ι → Set Config} (detect : ∀ i, Detects (fun n => M n i) (fun n => E n i)) :
    ∃ L, Tendsto (fun n => (crit).real (⋂ i, E n i)) atTop (𝓝 L) := by
  obtain ⟨R,est⟩ := events_large (ι:=ι)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (large.eventually (eventually_ge_atTop R))
  have later : Tendsto (fun n : ℕ => n+k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
  obtain ⟨L,hL⟩ := est (fun n => U (n+k)) (fun _ => dom _) (fun n => hk _ (Nat.le_add_left k n))
    (large.comp later) (fun n => D (n+k)) (fun n => M (n+k)) w (fun i => (widths i).comp later)
    (fun n => E (n+k)) (fun i => (detect i).along later)
  exact ⟨L,(tendsto_add_atTop_iff_nat k).mp hL⟩

#print axioms events

end Shadow

end
end KiwiLean.R404.Triangular.Drive
