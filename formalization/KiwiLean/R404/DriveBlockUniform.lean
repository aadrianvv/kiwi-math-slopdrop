import KiwiLean.R404.DriveBlockDiagonal

/-! A sequential vanishing assertion for nonnegative costs implies
a uniform bound on sufficiently large arithmetic means for one fixed
accuracy parameter. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

namespace Diagonal

variable {α : Type} {P : ℕ → ℕ → α → Prop} {g : ℕ → α → ℝ} {a : ℝ} {N : ℕ → ℕ}


theorem uniform (b : ∀ i x, g i x ∈ Icc 0 1)
    (seq : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ x : ℕ → α, (∀ i, P (k i) i (x i)) →
      Mean (fun i => g i (x i)) 0) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x : ℕ → α, (∀ i, P K i (x i)) →
      Exact.total (fun i => g i (x i)) n ≤ ε*n := by
  by_contra fail
  have bad (j t : ℕ) : ∃ (m : ℕ) (x : ℕ → α), t < m ∧ (t:ℝ) < ε/2*m ∧
      (∀ i, P j i (x i)) ∧ ε*m < Exact.total (fun i => g i (x i)) m := by
    obtain ⟨B,hB⟩ := exists_nat_gt ((t:ℝ)/(ε/2))
    by_contra miss
    apply fail
    refine ⟨j,?_⟩
    filter_upwards [eventually_gt_atTop t,eventually_ge_atTop B] with m h q x ok
    have high := (div_lt_iff₀ (half_pos p)).mp
      (hB.trans_le (show (B:ℝ) ≤ m by exact_mod_cast q))
    exact le_of_not_gt fun gt => miss ⟨m,x,h,by linarith,ok,gt⟩
  choose M X h using bad
  let N : ℕ → ℕ := fun i => Nat.rec (motive:=fun _ => ℕ) 0 (fun j t => M (j+1) t) i
  have inc : StrictMono N := strictMono_nat_of_lt_succ fun i => (h (i+1) (N i)).1
  obtain ⟨k,inf,eq⟩ := stages inc
  let x := fun i => X (k i) (N (k i - 1)) i
  have ok : ∀ i, P (k i) i (x i) := fun i => (h _ _).2.2.1 _
  obtain ⟨J,cost⟩ := eventually_atTop.mp ((seq k inf x ok).error (half_pos p))
  have small := (cost (N (J+1)) ((Nat.le_succ J).trans (inc.id_le _))).2
  let y := X (J+1) (N J)
  have pay := past (h:=fun i => g i (x i)) (f:=fun i => g i (y i)) (u:=N J) (v:=N (J+1))
    (fun i => (b _ _).1) (fun i => (b _ _).2) (fun i a l => by simp [x,y,eq J i a l])
  have hi := (h (J+1) (N J)).2.1
  rw [show M (J+1) (N J) = N (J+1) from rfl] at hi
  have lo : ε*N (J+1) < Exact.total (fun i => g i (y i)) (N (J+1)) := (h (J+1) (N J)).2.2.2
  linarith only [small,pay,hi,lo]

#print axioms uniform

end Diagonal

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
