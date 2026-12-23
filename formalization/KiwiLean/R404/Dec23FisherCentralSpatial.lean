import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R404.Dec23MovingRadiusArms

/-! All the literal finite-scale FISHER inputs from the genuine disk amplitude:
no one-arm comparison at the perturbed parameter, rectangle derivative estimate,
crossing estimates, BK, or prepared replacement law is taken as an input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Filter Real RectPivotal
open KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem reads_origin_strip (n:ℕ) : EventReads (finite_boxAround 0 (803*n)).toFinset
    (horizontalRect 0 0 (803*n) n) := by
  intro ω ν he
  apply propext
  apply local_horizontalRect
  intro z hz
  apply he
  rw [Set.Finite.coe_toFinset]
  change ((0:ℤ)≤z.1 ∧ z.1≤0+((803*n:ℕ):ℤ)) ∧ ((0:ℤ)≤z.2 ∧ z.2≤0+(n:ℤ)) at hz
  change max (z.1-0).natAbs (z.2-0).natAbs≤803*n
  omega

/-- Both colors of the complete finite strip window, simultaneously in n≤l,
with no pivotal or near-critical comparison premise. -/
theorem moving_two_color_strip_windows :
    ∃ e q : ℝ, 0<e ∧ 0<q ∧ ∃ L:ℕ, ∀ l, L≤l → ∀p:Icc (0:ℝ) 1,
      sizeObservationScale (observationArea (803*l))*|2*(p:ℝ)-1|≤e →
      StripWindow p q l ∧ StripWindow (unitInterval.symm p) q l := by
  obtain ⟨q,qp,crit⟩:=record_full_strip_bound
  obtain ⟨e,ep,h⟩:=stable_rare_cylinders (H:=0) qp (by norm_num)
  obtain ⟨L,step⟩:=eventually_atTop.mp h
  refine ⟨e,q/2,ep,by positivity,L,?_⟩
  intro l hl p small
  have large:L≤observationArea (803*l):=hl.trans ((by omega:l≤3*(803*l)).trans (three_le_area _))
  have window (u:Icc (0:ℝ) 1) (close:sizeObservationScale (observationArea (803*l))*|2*(u:ℝ)-1|≤e):
      StripWindow u (q/2) l:=by
    refine ⟨by positivity,?_⟩
    intro n hn hnl
    have low:q*(observationArea (803*l):ℝ)^(-(0:ℝ))≤(siteLaw critical).real (horizontalRect 0 0 (803*n) n):=by
      simpa using crit n hn
    obtain ⟨lo,_⟩:=step _ large _ _ (reads_origin_strip n)
      (radius_area (z:=0) (l:=803*l) (by omega:803*n≤3*(803*l))) low u close
    exact (div_le_div_of_nonneg_right (crit n hn) (by norm_num:(0:ℝ)≤2)).trans lo
  refine ⟨window p small,window _ ?_⟩
  rwa [unitInterval.coe_symm_eq,show 2*(1-(p:ℝ))-1= -(2*(p:ℝ)-1) by ring,abs_neg]

theorem critical_fisher_all_shells_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) :
    ∃ K k a:ℝ, 0<K ∧ 0<k ∧ 0<a ∧ a≤1 ∧ ∀ s:ℕ, 0<s →
      FisherPublishedInputs s 80 critical K k (a^4) a (a^4) (a^4) a := by
  obtain ⟨q,qp,win⟩:=record_critical_strip_windows
  obtain ⟨K,k,Kp,kp,arms⟩:=critical_box_arms_from_disk_limit hc lim
  have q1 : q≤1 := ((win 1).lower 1 (by decide) le_rfl).trans measureReal_le_one
  refine ⟨K,k,q^201,Kp,kp,pow_pos qp _,pow_le_one₀ qp.le q1,?_⟩
  intro s sp
  have black:StripWindow (unitInterval.symm critical) q s:=by
    have pc:unitInterval.symm critical=critical:=by apply Subtype.ext;change 1-(1/2:ℝ)=1/2;norm_num
    rw [pc];exact win s
  exact fisher_from_true_strips (J:=100) (fun n np _=>(arms n np).2) (fun n np _=>(arms n np).1)
    (win s) black sp (by omega) (by decide) (by decide) (by omega)

/-- Every ordinary Fisher trial up to the moving shell, with common positive
constants independent of shell, radius, parameter and observation center. -/
theorem moving_fisher_all_shells_from_disk {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) :
    ∃ e K k a:ℝ,0<e ∧ 0<K ∧ 0<k ∧ 0<a ∧ a≤1 ∧ ∃ L:ℕ, ∀ l, L≤l → ∀p:Icc (0:ℝ) 1,
      sizeObservationScale (observationArea (803*l))*|2*(p:ℝ)-1|≤e →
      ∀ s:ℕ, 0<s → s≤l → FisherPublishedInputs s 80 p K k (a^4) a (a^4) (a^4) a := by
  obtain ⟨e,k,K,ep,kp,Kp,L,arms⟩:=moving_radius_arms_from_disk hc lim
  obtain ⟨f,q,fp,qp,M,W⟩:=moving_two_color_strip_windows
  have smallc : sizeObservationScale (observationArea (803*(max M 1)))*|2*(critical:ℝ)-1|≤f := by
    simpa only [show 2*(critical:ℝ)-1=0 by norm_num [critical],abs_zero,mul_zero] using fp.le
  have q1 : q≤1 := ((W (max M 1) (le_max_left ..) critical smallc).1.lower 1 (by decide) (le_max_right ..)).trans measureReal_le_one
  refine ⟨min e f,K,k,q^201,lt_min ep fp,Kp,kp,pow_pos qp _,pow_le_one₀ qp.le q1,max L M,?_⟩
  intro l hl p small s sp sl
  obtain ⟨red,black⟩:=W l ((le_max_right _ _).trans hl) p (small.trans (min_le_right _ _))
  have H:=arms (803*l) (((le_max_left _ _).trans hl).trans (by omega)) p (small.trans (min_le_left _ _))
  have base (n:ℕ) (np:0<n) (ran:n≤4*s) :=
    H n np (by omega : n≤3*(803*l)) 0
  apply fisher_from_true_strips (J:=100) _ _ red black sp (by omega) (by decide) (by decide) (by omega)
  · intro n np nr
    rw [←origin_fullPlaneArm_eq_radius np]
    exact (base n np nr).2
  · intro n np nr
    rw [←origin_fullPlaneArm_eq_radius np]
    exact (base n np nr).1

#print axioms moving_two_color_strip_windows
#print axioms critical_fisher_all_shells_from_disk
#print axioms moving_fisher_all_shells_from_disk
end KiwiLean.R404.Triangular.RecordCross
end
