import KiwiLean.R404.DriveForceWalls
import KiwiLean.R404.DriveBlockArray

/-! The sum of the probabilities of individual decisive blocks on
all candidate translates of a line is small. A line may move
by any prescribed positive fraction of the full mesh size. -/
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


def fragile (T : Query) (n t : ℕ) (F : Finset Site) :=
  {ω | ∃ z ∈ F, ∃ ν : Config, EqOn ω ν (boxAround z (t/16))ᶜ ∧
    ¬ (ω ∈ T.vote n ↔ ν ∈ T.vote n)}

theorem fragile_cost (T : Query) (n t : ℕ) (F : Finset Site) :
    Exact.mass (fragile T n t F) ≤
      ∑ z ∈ F, Exact.mass (switchable (T.vote n) (boxAround z (t/16))) := by
  let G := fun z => switchable (T.vote n) (boxAround z (t/16))
  have sub : fragile T n t F ⊆ ⋃ z ∈ F, G z := by
    rintro ω ⟨z,m,ν,e,d⟩
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨m,critical_box e d⟩⟩
  exact (measureReal_mono sub (measure_ne_top (crit) _)).trans (measureReal_biUnion_finset_le ..)

theorem sweep (T : Query) {ε : ℝ} (p : 0 < ε) {C : ℕ} (cp : 0 < C) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 320 ≤ t → ∀ n : ℕ, K*t ≤ n →
      ∀ l : ℕ, n ≤ l*(3*C)*t → ∀ F, Aligned F t →
        ∑ i ∈ Finset.range l, Exact.mass (fragile T n t (displaced F (shift t i))) ≤ l*ε := by
  have pos : 0 < (C:ℝ) := by exact_mod_cast cp
  obtain ⟨K,k,cost⟩ := decisive T (ε:=ε/(3*C)) (by positivity)
  refine ⟨K,k,?_⟩
  intro t ht n big l hi F h
  have dis : (Finset.range l : Set ℕ).PairwiseDisjoint (fun i => displaced F (shift t i)) := by
    intro i _ j _ e
    apply Finset.disjoint_left.mpr
    intro x a b
    have mem : x ∈ boxAround x t := by simp [boxAround,latticeDist_self]
    exact Set.disjoint_left.mp (diff h (by omega) i j e a b) mem mem
  have b := cost t ht n big _ hi _ (packed_shifts h (by omega) l)
  rw [Finset.sum_biUnion dis] at b
  refine (Finset.sum_le_sum (fun i _ => fragile_cost T n t (displaced F (shift t i)))).trans
    (b.trans_eq ?_)
  push_cast
  field_simp

#print axioms sweep

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
