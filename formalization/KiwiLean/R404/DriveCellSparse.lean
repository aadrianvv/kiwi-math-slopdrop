import KiwiLean.R404.DriveCellOdds

/-! Slow decrease extends approximation on an arbitrary progression
to convergence on all integer meshes. The step and offset may depend
on the required accuracy. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {k : ℕ} {a d : ℤ}

namespace Contact

variable {F : ι → Query}

def Sparse (f : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (d k : ℕ) (g : ℕ → ℝ) (v : ℝ), 0 < d ∧ 0 < k ∧ Tendsto g atTop (𝓝 v) ∧
    ∀ᶠ n in atTop, |f (d * odd (k*n)) - g n| ≤ ε

theorem Sparse.limit {f : ℕ → ℝ} (pay : Sparse f) (h : Slow f) :
    ∃ v, Tendsto f atTop (𝓝 v) := by
  apply h.sparse
  intro ε ep
  have p : 0 < ε/4 := by positivity
  obtain ⟨d,k,g,v,dp,kp,hv,ok⟩ := pay _ p
  let M := d*(2*k)
  have mp : 0 < M := by unfold M;positivity
  have md : d ≤ M := Nat.le_mul_of_pos_right _ (by omega)
  have off (n : ℕ) : d * odd (k*n) = M*n+d := by unfold odd M;ring
  obtain ⟨A,step⟩ := h _ p
  obtain ⟨N,high⟩ := eventually_atTop.mp (ok.and (Metric.tendsto_nhds.mp hv _ p))
  have near (n) (hn : N ≤ n) : |f (M*n+d)-v| ≤ ε/2 := by
    obtain ⟨e,b⟩ := high n hn
    rw [off,abs_le] at e
    rw [Real.dist_eq,abs_lt] at b
    rw [abs_le]
    constructor <;> linarith
  refine ⟨M,fun _ => v,v,mp,tendsto_const_nhds,?_⟩
  filter_upwards [eventually_ge_atTop (N+M*A+1)] with n big
  obtain _|n := n
  · omega
  have low := Nat.le_mul_of_pos_left n mp
  have large := Nat.le_mul_of_pos_left A mp
  have high := step (M*(n+1)) (by rw [Nat.mul_succ];omega) d
    ((Nat.mul_le_mul_right A md).trans (by rw [Nat.mul_succ];omega))
  have left := step (M*n+d) (by omega) (M-d)
    ((Nat.mul_le_mul_right A (Nat.sub_le _ _)).trans (by omega))
  rw [show M*n+d+(M-d) = M*(n+1) by rw [Nat.mul_succ];omega] at left
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (near n (by omega)),abs_le.mp (near (n+1) (by omega))]

theorem Sparse.complement {f : ℕ → ℝ} (pay : Sparse f) : Sparse (fun i => 1-f i) := by
  intro ε ep
  obtain ⟨d,k,g,v,dp,p,lim,ok⟩ := pay _ ep
  refine ⟨d,k,_,_,dp,p,lim.const_sub 1,?_⟩
  filter_upwards [ok] with n h
  have eq : 1 - f (d * odd (k*n)) - (1 - g n) = -(f (d * odd (k*n)) - g n) := by ring
  simpa only [eq,abs_neg] using h

#print axioms Sparse.limit

end Contact

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
