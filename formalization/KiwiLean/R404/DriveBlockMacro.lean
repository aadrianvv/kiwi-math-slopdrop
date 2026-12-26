import KiwiLean.R404.DriveBlockUniform
import KiwiLean.R404.DriveBlockTogether

/-! Macroscopic strip stability. Given a fixed accuracy, one may
refill strips with a fixed positive fractional width on all boards.
The bound is uniform over changes of the positions, orientations
and subsets with the lattice scale. -/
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

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


variable (κ : Type) [Fintype κ] [Fintype ι]

def Fits (K n : ℕ) (L : κ → Set Site) := ∀ j, ∃ b a, Strip b a (n/K) (L j)

theorem macro_loss (J : ι → Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ L : ℕ → κ → Set Site,
      (∀ n, Fits κ K n (L n)) →
      Exact.total (fun n => loss (Query.panel J n) (⋃ j, L n j)) N ≤ ε*N := by
  let g := fun (n : ℕ) (L : κ → Set Site) => loss (Query.panel J n) (⋃ j, L j)
  let P := fun (K n : ℕ) (L : κ → Set Site) => Fits κ (K+1) n L
  have v (k : ℕ → ℕ) (inf : Tendsto k atTop atTop)
      (L : ℕ → κ → Set Site) (h : ∀ i, P (k i) i (L i)) : Mean (fun i => g i (L i)) 0 := by
    have sm : SlowWidth (fun i => i/(k i+1)) := by
      intro c
      filter_upwards [inf.eventually (eventually_ge_atTop c)] with i le
      exact (Nat.mul_le_mul_right _ (le.trans (Nat.le_succ _))).trans (Nat.mul_div_le i _)
    exact panel J (L:=fun j i => L i j) (fun _ => sm) (fun j i => h i j)
  obtain ⟨K,q⟩ := Diagonal.uniform (g:=g) (P:=P)
    (fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩) v p
  exact ⟨K+1,Nat.succ_pos _,q⟩

theorem macro_agree (J : ι → Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ L : ℕ → κ → Set Site,
      (∀ n, Fits κ K n (L n)) →
      ∀ (μ : ℕ → Measure (Config × Config)) [∀ n, IsProbabilityMeasure (μ n)],
      (∀ n, Coupled (⋃ j, L n j) (μ n)) →
      Exact.total (fun n => (μ n).real (different (Query.panel J n))) N ≤ ε*N := by
  obtain ⟨K,k,q⟩ := macro_loss κ J (half_pos p)
  refine ⟨K,k,?_⟩
  filter_upwards [q] with N h L fit μ _ same
  have high := mul_le_mul_of_nonneg_left (h L fit) (show (0:ℝ) ≤ 2 by norm_num)
  unfold Exact.total at high ⊢
  rw [Finset.mul_sum] at high
  exact (Finset.sum_le_sum (fun n _ => (same n).bound (Query.panel_ms J n))).trans
    (high.trans_eq (by ring))

#print axioms macro_agree

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
