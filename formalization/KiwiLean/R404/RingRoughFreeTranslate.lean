import KiwiLean.R404.RingRoughFreeResult

/-! Marginal stability under dilation gives translation
stability for each segment query. Two translated copies fit inside
one common enlargement with a displacement equal to the scale step. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

variable {D P Q : Rect} {b : Bool}

theorem shift_price {A B C : Set Config} (a : MeasurableSet A) (b : MeasurableSet B)
    (c : MeasurableSet C) {ε : ℝ} (eq : mass B = mass A) (near : mass C - mass A ≤ ε)
    (u : mass (A \ C) ≤ ε) (v : mass (B \ C) ≤ ε) : mass (errors A B) ≤ 6*ε := by
  have one {X : Set Config} (m : MeasurableSet X) (e : mass X = mass A)
      (w : mass (X \ C) ≤ ε) : mass (errors X C) ≤ 3*ε := by
    have r := measureReal_sdiff_add_inter (μ:=siteLaw critical) (s:=X) c
    have s := measureReal_sdiff_add_inter (μ:=siteLaw critical) (s:=C) m
    rw [inter_comm C] at s
    apply (measureReal_union_le ..).trans
    unfold mass at *
    linarith
  apply (error_trans _ _ C).trans
  linarith [one a rfl u,one b eq v]

theorem Geometry.slide (h : Geometry D P Q) (ok : Steady (link D P Q b))
    (j : ℕ) {ε : ℝ} (ep : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      mass (errors (link D P Q b (K*n))
        (shiftConfig (↑(j*n),↑(j*n)) ⁻¹' link D P Q b (K*n))) ≤ ε := by
  let z : Site := (D.xlo,D.ylo)
  let w : Site := (D.xlo+1,D.ylo+1)
  have f : Fits D 1 z 0 := by
    simp only [Fits,z,Nat.cast_one,Nat.cast_zero,sub_zero,mul_one]
    exact ⟨le_rfl,h.size.1.le,le_rfl,h.size.2.le⟩
  have g : Fits D 1 w 0 := by
    simp only [Fits,w,Nat.cast_one,Nat.cast_zero,sub_zero,mul_one]
    exact ⟨by omega,h.size.1,by omega,h.size.2⟩
  have pos : 0 < ε/6 := by positivity
  obtain ⟨X,u⟩ := h.compare b f pos
  obtain ⟨Y,v⟩ := h.compare b g pos
  obtain ⟨Z,t⟩ := ok _ pos
  filter_upwards [eventually_gt_atTop (j*(X+Y+Z))] with K big
  filter_upwards [eventually_ge_atTop (X+Y+Z)] with n high
  have kp : 0 < K := by omega
  have low := high.trans (Nat.le_mul_of_pos_left _ kp)
  have sm (i) (hi : i ≤ X+Y+Z) : j*n*i ≤ K*n := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left j hi).trans big.le)
  let a := K*n
  let l := j*n
  let E := link D P Q b
  let A := E a
  let C := shiftConfig (-dilate l z) ⁻¹' E (a+l)
  let B := shiftConfig (l,l) ⁻¹' A
  have one := u a (by unfold a;omega) l (sm X (by omega))
  have two := v a (by unfold a;omega) l (sm Y (by omega))
  simp only [zero_mul,one_mul,add_zero] at one two
  have eq : B \ C = shiftConfig (l,l) ⁻¹'
      (A \ (shiftConfig (-dilate l w) ⁻¹' E (a+l))) := by
    have comp : shiftConfig (-dilate l z) = shiftConfig (-dilate l w) ∘ shiftConfig (l,l) := by
      ext ω x
      simp only [shiftConfig,Function.comp_apply]
      congr 1
      ext <;> simp [dilate,z,w] <;> ring
    unfold C
    rw [comp]
    rfl
  have me (i) : MeasurableSet (E i) := path_ms ..
  have pay : mass (B \ C) ≤ ε/6 := by
    rw [eq,mass,(measurePreserving_shiftConfig critical _).measureReal_preimage
      ((me _).diff ((measurePreserving_shiftConfig critical _).measurable (me _))).nullMeasurableSet]
    exact two
  have near : mass C-mass A ≤ ε/6 := by
    have e : mass C = mass (E (a+l)) :=
      (measurePreserving_shiftConfig critical _).measureReal_preimage (me _).nullMeasurableSet
    rw [e]
    have h := (mass_errors A (E (a+l))).trans (t a (by unfold a;omega) l (sm Z (by omega)))
    linarith [(abs_le.mp h).1]
  have s := shift_price (me a)
    ((measurePreserving_shiftConfig critical (l,l)).measurable (me a))
    ((measurePreserving_shiftConfig critical (-dilate l z)).measurable (me (a+l)))
    ((measurePreserving_shiftConfig critical _).measureReal_preimage (me a).nullMeasurableSet)
    near one pay
  exact s.trans_eq (by ring)

#print axioms Geometry.slide

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
