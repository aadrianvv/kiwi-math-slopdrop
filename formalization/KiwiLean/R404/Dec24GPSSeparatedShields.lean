import KiwiLean.R398.CircuitStage
import Mathlib.MeasureTheory.Measure.Real

/-! Literal RSW circuits tested in *disjoint* deterministic square bands.
Absence of every buffer shield costs one fixed factor per band, and remains
independent of any finite observable supported in the unused sites. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal Classical

def shieldBand (t : ℕ) : Set Site := {z | t/2≤latticeDist 0 z ∧ z∈boxAround 0 t}

theorem shieldBand_local (t : ℕ) : SiteLocal (shieldBand t) (trialSuccess t) := by
  intro w v eq
  refine ⟨?_,?_⟩
  · rintro ⟨C,h⟩
    exact ⟨C,fun x hx => (eq x ⟨C.boundary_lower hx,C.boundary_subset_box hx⟩).symm.trans (h hx)⟩
  · rintro ⟨C,h⟩
    exact ⟨C,fun x hx => (eq x ⟨C.boundary_lower hx,C.boundary_subset_box hx⟩).trans (h hx)⟩

def noShield (a : ℕ) : ℕ → Set Config
  | 0 => univ
  | m+1 => noShield a m ∩ (trialSuccess (a*4^(m+1)))ᶜ

def shieldingSites (a m : ℕ) := boxAround (0:Site) (a*4^m) \ boxAround 0 a

theorem noShield_local {a : ℕ} (a0 : 0<a) (m : ℕ) : SiteLocal (shieldingSites a m) (noShield a m) := by
  induction m with
  | zero => intro w v _;rfl
  | succ m ih =>
    have inc : a*4^m ≤ a*4^(m+1) := by rw [pow_succ,←Nat.mul_assoc];omega
    have low : 0<a*4^m := Nat.mul_pos a0 (pow_pos (by decide) _)
    intro w v hw
    have A := ih (ω:=w) (ν:=v) (fun z hz => hw z ⟨(show latticeDist 0 z≤a*4^m from hz.1).trans inc,hz.2⟩)
    have C := shieldBand_local (a*4^(m+1)) (ω:=w) (ν:=v) (fun z hz => hw z ⟨hz.2,by
      change ¬latticeDist 0 z≤a
      have lo := hz.1
      change (a*4^(m+1))/2≤latticeDist 0 z at lo
      rw [pow_succ,←Nat.mul_assoc] at lo
      have aa : a ≤ a*4^m := le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow m 4 (by decide))
      omega⟩)
    exact and_congr A (not_congr C)

theorem noShield_price {c : ℝ} (rs : AnnularSearchRSW c) {a : ℕ} (large : 20≤a) (m : ℕ) :
    (siteLaw critical).real (noShield a m) ≤ (1-c)^m := by
  have ap : 0<a := by omega
  have capset (D : Set Config) : (siteLaw critical).real D≤1 :=
    (measureReal_mono (subset_univ D)).trans_eq probReal_univ
  have cp : c≤1 := (rs.lower a large).trans (capset _)
  induction m with
  | zero => simp [noShield]
  | succ m ih =>
    let t := a*4^(m+1)
    have grow : a≤a*4^m := le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow m 4 (by decide))
    have top : 20≤t := large.trans (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ 4 (by decide)))
    have dis : Disjoint (shieldingSites a m) (shieldBand t) := by
      apply disjoint_left.mpr
      intro z old new
      have high : latticeDist 0 z≤a*4^m := old.1
      have low : t/2≤latticeDist 0 z := new.1
      dsimp [t] at low
      rw [pow_succ,←Nat.mul_assoc] at low
      omega
    have independent := local_independent ((finite_boxAround 0 _).subset sdiff_subset)
      ((finite_boxAround 0 t).subset (show shieldBand t⊆boxAround 0 t from fun _ h => h.2)) dis
      (fun w v hw => noShield_local ap m (ω:=w) (ν:=v) hw)
      (fun w v hw => not_congr (shieldBand_local t (ω:=w) (ν:=v) hw))
    change (siteLaw critical).real (noShield a m∩(trialSuccess t)ᶜ) ≤ _
    have sep : (siteLaw critical).real (noShield a m∩(trialSuccess t)ᶜ) =
        (siteLaw critical).real (noShield a m)*(siteLaw critical).real (trialSuccess t)ᶜ := by
      exact (congrArg ENNReal.toReal independent).trans ENNReal.toReal_mul
    rw [sep,measureReal_compl ((trialSuccess_local t).measurableSet (finite_boxAround 0 t)),
      probReal_univ,pow_succ]
    exact mul_le_mul ih (sub_le_sub_left (rs.lower t top) 1) (sub_nonneg.mpr (capset _))
      (pow_nonneg (sub_nonneg.mpr cp) _)

#print axioms noShield_price
end KiwiLean.R404.GPSOccupation
end
