import KiwiLean.R404.DriveArcMean

/-! Joint convergence of all finite products of tests against painted
regions sharing a starting corner. The same percolation realization
controls every region. Their terminal corners and test functions
may all vary with the mesh. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {ι : Type} [Nonempty ι]

def jointMean {U : Set Site} {D : Pointed U} (s : Finset ι) (M : ι → Mark D)
    (G : ι → Set ℂ → ℝ) :=
  ∫ ω, ∏ i ∈ s, G i (D.relative '' tileRegion ((M i).body ω)) ∂crit

theorem joint_large :
    ∃ R : ℝ, ∀ U : ℕ → Set Site, (∀ n, Domain (U n)) → (∀ n, R ≤ radius (U n)) →
      Tendsto (fun n => radius (U n)) atTop atTop → ∀ D : ∀ n, Pointed (U n),
      ∀ M : ∀ n, ι → Mark (D n), ∀ w : ι → ℝ,
      (∀ i, Tendsto (fun n => (M n i).width) atTop (𝓝 (w i))) →
      ∀ (s : Finset ι) (G : ι → Set ℂ → ℝ) (H : ℕ → ι → Set ℂ → ℝ),
      (∀ i, VariableTest (fun n => H n i) (G i)) →
      ∃ L, Tendsto (fun n => jointMean s (M n) (H n)) atTop (𝓝 L) := by
  obtain ⟨q,p,K,C,R,qp,pp,lt,ak,cp,build⟩ := simultaneous ι
  refine ⟨R,?_⟩
  intro U dom big large D M w widths s G H g
  choose P ctl eq seeds using fun n => build _ (dom n) (big n) (D n) (M n)
  choose T wd body using seeds
  have init (i) : Tendsto (fun n => ((T n i).mark (P n).first).angle) atTop (𝓝 (2*π-w i)) := by
    simp_rw [Mark.angle,wd]
    exact (widths i).const_sub _
  let Y := fun i n ω => H n i ((T n i).actual ω)
  have read (i) : Readable P (Y i) :=
    readable P (fun n => T n i) dom ctl large qp (ringExponent_pos pp lt) ak cp (init i) (g i)
  obtain ⟨L,limit⟩ := (Readable.product s read).limit (fun n => (dom n).1) large qp (by norm_num)
  refine ⟨L,limit.congr ?_⟩
  intro n
  simp only [Y,TrackArc.actual,eq n,body n,jointMean]

theorem joint {U : ℕ → Set Site} (dom : ∀ n, Domain (U n))
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    {D : ∀ n, Pointed (U n)} (M : ∀ n, ι → Mark (D n))
    {w : ι → ℝ} (widths : ∀ i, Tendsto (fun n => (M n i).width) atTop (𝓝 (w i)))
    (s : Finset ι) {G : ι → Set ℂ → ℝ} {H : ℕ → ι → Set ℂ → ℝ}
    (g : ∀ i, VariableTest (fun n => H n i) (G i)) :
    ∃ L, Tendsto (fun n => jointMean s (M n) (H n)) atTop (𝓝 L) := by
  obtain ⟨R,est⟩ := joint_large (ι:=ι)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (large.eventually (eventually_ge_atTop R))
  have later : Tendsto (fun n : ℕ => n+k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
  obtain ⟨L,hL⟩ := est (fun n => U (n+k)) (fun _ => dom _) (fun n => hk _ (Nat.le_add_left k n))
    (large.comp later) (fun n => D (n+k)) (fun n => M (n+k)) w (fun i => (widths i).comp later)
    s G (fun n => H (n+k)) (fun i =>
      ⟨fun _ => (g i).unit _,fun _ hi => (g i).kernel _ (later.comp hi)⟩)
  exact ⟨L,(tendsto_add_atTop_iff_nat k).mp hL⟩

#print axioms joint

end Shadow

end
end KiwiLean.R404.Triangular.Drive
