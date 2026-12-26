import KiwiLean.R404.DriveArcMean

/-! Weak law in prescribed pointed charts for the actual region
left by a single wired white arc. It suffices that the angular lengths
converge, with no restriction at either endpoint. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

local notation "crit" => siteLaw critical

def mean {U : Set Site} {D : Pointed U} (M : Mark D) (G : Set ℂ → ℝ) :=
  ∫ ω, G (D.relative '' tileRegion (region U M.white ω)) ∂crit

theorem on_large :
    ∃ R : ℝ, ∀ U : ℕ → Set Site, (∀ n, Domain (U n)) → (∀ n, R ≤ radius (U n)) →
      Tendsto (fun n => radius (U n)) atTop atTop → ∀ D : ∀ n, Pointed (U n),
      ∀ M : ∀ n, Mark (D n), ∀ w : ℝ, Tendsto (fun n => (M n).width) atTop (𝓝 w) →
      ∀ G H, VariableTest H G → ∃ L : ℝ, Tendsto (fun n => mean (M n) (H n)) atTop (𝓝 L) := by
  obtain ⟨q,p,K,C,R,qp,pp,lt,ak,cp,build⟩ := Shadow.pointed_controlled
  refine ⟨R,?_⟩
  intro U dom big large D M w widths G H g
  choose P ctl eq T wd body using fun n => build _ (dom n) (big n) (D n) (M n)
  have init : Tendsto (fun n => ((T n).mark (P n).first).angle) atTop (𝓝 (2*π-w)) := by
    simp_rw [Mark.angle,wd]
    exact widths.const_sub _
  obtain ⟨L,limit⟩ := weak_law P T dom ctl large qp (ringExponent_pos pp lt) ak cp init g
  refine ⟨L,limit.congr ?_⟩
  intro n
  simp_rw [TrackArc.actual,eq n,body n]
  rfl

theorem law {U : ℕ → Set Site} (dom : ∀ n, Domain (U n))
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    {D : ∀ n, Pointed (U n)} (M : ∀ n, Mark (D n))
    {w : ℝ} (widths : Tendsto (fun n => (M n).width) atTop (𝓝 w))
    {G : Set ℂ → ℝ} {H : ℕ → Set ℂ → ℝ} (g : VariableTest H G) :
    ∃ L : ℝ, Tendsto (fun n => mean (M n) (H n)) atTop (𝓝 L) := by
  obtain ⟨R,est⟩ := on_large
  obtain ⟨k,hk⟩ := eventually_atTop.mp (large.eventually (eventually_ge_atTop R))
  have later : Tendsto (fun n : ℕ => n+k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n k) tendsto_id
  obtain ⟨L,hL⟩ := est (fun n => U (n+k)) (fun _ => dom _) (fun n => hk _ (Nat.le_add_left k n))
    (large.comp later) (fun n => D (n+k)) (fun n => M (n+k)) w (widths.comp later)
    G (fun n => H (n+k)) ⟨fun _ => g.unit _,fun _ hi => g.kernel _ (later.comp hi)⟩
  refine ⟨L,?_⟩
  apply (tendsto_add_atTop_iff_nat k).mp
  exact hL

#print axioms law

end Shadow

end
end KiwiLean.R404.Triangular.Drive
