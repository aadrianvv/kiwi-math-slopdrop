import KiwiLean.R404.DriveOptional
import KiwiLean.R404.DriveClock

/-! First entry into an angular boundary layer, capped by
the deterministic round count. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

def theta (ω : Config) (j : ℕ) := (P.view (P.stage j ω)).state.angle

def layerHit (δ : ℝ) (ω : Config) := Nat.find
  (show ∃ j, j = U.ncard ∨ 2*π-theta P ω j ≤ δ from ⟨_,Or.inl rfl⟩)

theorem hit_spec (δ : ℝ) (ω : Config) :
    layerHit P δ ω = U.ncard ∨ 2*π-theta P ω (layerHit P δ ω) ≤ δ := by
  unfold layerHit
  exact Nat.find_spec (show ∃ j, j = U.ncard ∨ 2*π-theta P ω j ≤ δ from ⟨_,Or.inl rfl⟩)

theorem hit_le {δ : ℝ} {ω : Config} {j : ℕ}
    (h : j = U.ncard ∨ 2*π-theta P ω j ≤ δ) : layerHit P δ ω ≤ j := Nat.find_min' _ h

theorem hit_bound (δ : ℝ) (ω : Config) : layerHit P δ ω ≤ U.ncard := hit_le P (.inl rfl)

theorem hit_history {δ : ℝ} {ω ν : Config}
    (eq : ∀ k ≤ layerHit P δ ω, P.stage k ω = P.stage k ν) :
    layerHit P δ ν ≤ layerHit P δ ω := by
  apply hit_le P
  unfold theta
  rw [← eq _ le_rfl]
  exact hit_spec P δ ω

theorem hit_reads (δ : ℝ) : Reads U (layerHit P δ) := by
  intro ω ν he
  exact le_antisymm (hit_history P (fun k _ => (P.locality k ω ν he).symm))
    (hit_history P (fun k _ => P.locality k ω ν he))

theorem hit_stop (δ : ℝ) : AdaptedStop P (layerHit P δ) := by
  refine ⟨hit_bound P δ,?_⟩
  intro j ω ν eq
  change layerHit P δ ω ≤ j.val ↔ layerHit P δ ν ≤ j.val
  exact ⟨fun h => (hit_history P (fun k hk => eq k (hk.trans h))).trans h,
    fun h => (hit_history P (fun k hk => (eq k (hk.trans h)).symm)).trans h⟩

def skipped (δ : ℝ) (ω : Config) :=
  exp (-time P ω (layerHit P δ ω)) - exp (-time P ω U.ncard)

theorem skipped_nonneg (δ : ℝ) (ω : Config) : 0 ≤ skipped P δ ω :=
  sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (time_mono P ω (hit_bound P δ ω))))

theorem skipped_local (δ : ℝ) : Reads U (skipped P δ) := by
  intro ω ν he
  unfold skipped time
  rw [hit_reads P δ ω ν he,P.locality _ ω ν he,P.locality _ ω ν he]

#print axioms hit_stop

end
end KiwiLean.R404.Triangular.Drive
