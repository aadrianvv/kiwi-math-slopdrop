import KiwiLean.R404.Dec24GPSActualOuterRecord
import KiwiLean.R404.Dec24GPSSeparatedShields

/-! Quantitative replacement of a genuinely nonlocal, distant physical
hexagon-circle contact by a finite exterior test. An extra rare local event
retains its own price, provided its bits avoid the separating bands. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm Pivotal KiwiLean.R404.GPSOccupation
open scoped ENNReal Classical

private theorem shells (a m : ℕ) {w : Config}
    (h : ∀j<m,w∉trialSuccess (a*4^(j+1))) : w∈noShield a m := by
  induction m with
  | zero => exact mem_univ _
  | succ m ih => exact ⟨ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),h m (Nat.lt_succ_self m)⟩

theorem missed_actual_circle_needs_all_failures {U : Set Site} {a m : ℕ} (a0 : 20≤a)
    {o : ℂ} {B : ℝ} {y : Site} (central : dist (center y) o≤B) (all : circleReadBoard o B⊆U)
    (room : ∀z∈boxAround 0 (a*4^m),dist (center z) o+1<B)
    (far : y∉boxAround 0 (a*4^m)) :
    {w | occupiedCircleGate o B w y} \
      (project (exteriorCoordinates U a) ⁻¹' exteriorCircleTest U a o B y) ⊆ noShield a m := by
  intro w lost
  apply shells
  intro j hj good
  let t:=a*4^(j+1)
  have cut : t≤a*4^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)
  have grow : a≤a*4^j := le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ 4 (by decide))
  have small : a≤t/4 := by dsimp [t];rw [pow_succ,←Nat.mul_assoc];omega
  have large : 20≤t := by omega
  obtain ⟨C,white⟩ := good
  have upper : C.inside ⊆ boxAround 0 (a*4^m) := fun z hz =>
    (show latticeDist 0 z≤t from C.inside_subset_box hz).trans cut
  have lower : boxAround 0 a ⊆ C.inside := fun z hz => C.inner_box_inside large
    ((show latticeDist 0 z≤a from hz).trans small)
  exact lost.2 ((circle_as_remote_record o B y central all C.val lower white (fun hy=>far (upper hy))
    (fun z hz => room z (upper hz))).mp lost.1)

theorem remote_circle_error_price {c : ℝ} (rs : AnnularSearchRSW c) {U : Set Site} {a m : ℕ} (a0 : 20≤a)
    {o : ℂ} {B : ℝ} {y : Site} (central : dist (center y) o≤B) (all : circleReadBoard o B⊆U)
    (room : ∀z∈boxAround 0 (a*4^m),dist (center z) o+1<B)
    (far : y∉boxAround 0 (a*4^m)) {A : Set Site} (finite : A.Finite)
    {E : Set Config} (loc : SiteLocal A E) (sep : Disjoint A (shieldingSites a m)) :
    (siteLaw critical).real (E ∩ ({w | occupiedCircleGate o B w y} \
      (project (exteriorCoordinates U a) ⁻¹' exteriorCircleTest U a o B y))) ≤
        (siteLaw critical).real E*(1-c)^m := by
  have h := missed_actual_circle_needs_all_failures a0 central all room far
  have P := local_independent finite ((finite_boxAround 0 _).subset sdiff_subset) sep
    (fun w v e => loc (ω:=w) (ν:=v) e)
    (fun w v e => noShield_local (show 0<a by omega) m (ω:=w) (ν:=v) e)
  have pair : (siteLaw critical).real (E∩noShield a m) =
      (siteLaw critical).real E * (siteLaw critical).real (noShield a m) :=
    (congrArg ENNReal.toReal P).trans ENNReal.toReal_mul
  exact ((measureReal_mono (inter_subset_inter_right _ h) (measure_ne_top _ _)).trans_eq pair).trans
    (mul_le_mul_of_nonneg_left (noShield_price rs a0 m) measureReal_nonneg)

#print axioms remote_circle_error_price
end KiwiLean.R404.Triangular.RecordCross
end
