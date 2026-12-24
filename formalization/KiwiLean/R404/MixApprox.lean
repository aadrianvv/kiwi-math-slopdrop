import KiwiLean.R404.MixError

/-! # Uniform approximation by two overlapping annuli -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

def broad (s r m t : ℕ) (E : Set Config) := mass (overlap s r m t ∩ E) / charge s t

def Approx (s r m t : ℕ) (ε : ℝ) :=
  ∀ E, law s t E ≤ broad s r m t E ∧ broad s r m t E ≤ law s t E + ε

variable {N : ℕ} {K L : ℝ}

theorem approx_gap (H : Rates K N) (lp : 1 ≤ L) (five : FiveOrder L) (ep : 0 < ε) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {s r t : ℕ}, s < r → B*r < t → N ≤ t → Approx s r (B*r) t ε := by
  obtain ⟨B,bp,good⟩ := choose_gap H lp five (half_pos ep)
  refine ⟨B*B,Nat.mul_pos (by omega) (by omega),?_⟩
  intro s r t sr rt nt E
  rw [mul_assoc] at rt ⊢
  have br : r+1 < B*r := by have := Nat.mul_le_mul_right r bp;omega
  have bb : B*r+1 < B*(B*r) := by have := Nat.mul_le_mul_right (B*r) bp;omega
  have pos := H.positive nt (show s < t by omega)
  constructor
  · exact div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter
      (overlap_crop sr.le (by omega) rt.le) Subset.rfl)) pos.le
  have incl : overlap s r (B*(B*r)) t ∩ E ⊆ (frozen 0 s t ∩ E) ∪
      (wrong s r (B*r) t ∪ wrong s (B*r) (B*(B*r)) t) := by
    rintro w ⟨h,e⟩
    exact (overlap_splice sr.le (by omega) br bb rt h).imp_left fun a => ⟨a,e⟩
  have bd := (measureReal_mono (μ:=siteLaw half) incl).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl ((measureReal_union_le ..).trans
      (add_le_add (good sr (by omega : B*r < t) nt) (good (by omega) rt nt)))))
  apply (div_le_div_of_nonneg_right bd pos.le).trans
  rw [add_div,add_div,mul_div_cancel_right₀ _ pos.ne',add_halves]
  exact le_rfl

#print axioms approx_gap
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
