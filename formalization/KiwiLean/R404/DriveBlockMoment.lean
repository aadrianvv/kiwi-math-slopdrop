import KiwiLean.R404.DriveBlockProjection

/-! The variance of the circuit sum is controlled by the expected
number of observed blocks, for any disjoint family. -/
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


def score (W : Site → Set Config) (t : ℕ) (F : Finset Site) (ω : Config) :=
  ∑ z ∈ F, note W t z ω

def Separated (F : Finset Site) (t : ℕ) :=
  (F : Set Site).PairwiseDisjoint (fun z => boxAround z t)

variable (h : Search A W)
include h

theorem score_integrable {f : Config → ℝ} (m : Bounded f) :
    Integrable (fun ω => score W t F ω * f ω) crit := by
  simp only [score,Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => ((note_bound h t i).mul m).integrable

theorem score_sum {f : Config → ℝ} (m : Bounded f) :
    (∫ ω, score W t F ω * f ω ∂crit) =
      ∑ i ∈ F, ∫ ω, note W t i ω * f ω ∂crit := by
  simp only [score,Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => ((note_bound h t i).mul m).integrable

theorem diagonal_le (z : Site) (t : ℕ) :
    (∫ ω, note W t z ω * note W t z ω ∂crit) ≤
      (crit).real (queried W (boxAround z t)) := by
  have m := observed h (boxAround z t)
  have eq : (crit).real (queried W (boxAround z t)) =
      ∫ ω, yes (queried W (boxAround z t)) ω ∂crit := by
    rw [yes,integral_indicator m,setIntegral_const,smul_eq_mul,mul_one]
  rw [eq]
  apply integral_mono ((note_bound h t z).mul (note_bound h t z)).integrable
    (bounded_yes m).integrable
  intro ω
  by_cases q : ω ∈ queried W (boxAround z t)
  · simp only [note,yes,indicator_of_mem q]
    nlinarith [(bounded z t).small ω,sq_abs (signal z t ω),abs_nonneg (signal z t ω)]
  simp [note,yes,q]

omit h in
private theorem expand (W : Site → Set Config) (t : ℕ) (F : Finset Site) (ω : Config) :
    score W t F ω ^2 = ∑ z ∈ F, score W t F ω * note W t z ω := by
  rw [sq,← Finset.mul_sum]
  rfl

theorem square_integrable : Integrable (fun ω => score W t F ω ^2) crit := by
  simp only [expand]
  exact integrable_finsetSum _ fun i _ => score_integrable h (note_bound h t i)

theorem moment (sep : Separated F t) :
    (∫ ω, score W t F ω ^2 ∂crit) ≤ ∑ z ∈ F, (crit).real (queried W (boxAround z t)) := by
  simp only [expand]
  rw [integral_finsetSum _ (fun i _ => score_integrable h (note_bound h t i))]
  refine Finset.sum_le_sum fun i m => ?_
  rw [score_sum h (note_bound h t i),Finset.sum_eq_single_of_mem i m]
  · exact diagonal_le h _ _
  exact fun j l e => off h (sep l m e)

#print axioms moment

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
