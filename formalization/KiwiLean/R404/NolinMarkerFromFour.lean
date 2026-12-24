import KiwiLean.R404.NolinMarkerScale
import KiwiLean.R404.NolinPrintedStrips
import KiwiLean.R404.Dec23UniformFisherWindow
import KiwiLean.R404.Dec23UniformWindowUpgrade

/-! Derive the entire one-word comparison from a single four-arm
window. Each threshold has its own fixed multiple of the reference
radius. At that multiple the two-sided arm estimates hold for the
given and critical biases at exactly the same radius. -/

noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory Filter Clock KiwiLean.R398.Arm
open scoped Topology

private theorem marker_scale_choice {A T ρ : ℝ} (Ap : 0 < A) (Tp : 0 < T) (rp : 0 < ρ)
    {e : ℝ} (len : ∀ p : Bias, (p:ℝ) ≠ 1/2 → |(p:ℝ)-1/2| ≤ ρ →
      (nolinLength e p:ℝ) ≤ A * referenceRadius p) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ (p : Bias) (n : ℕ), |(p:ℝ)-1/2| < ν →
      embeddedWindow p (nolinLength e) n → 1/4 ≤ (p:ℝ) ∧
        ∃ R : ℝ, T ≤ R ∧ |(p:ℝ)-1/2| ≤ R^(-(3/4:ℝ)) ∧ (n:ℝ) ≤ A*R := by
  let ν := min (1/4:ℝ) (min ρ (T^(-(3/4:ℝ))))
  refine ⟨ν,lt_min (by norm_num) (lt_min rp (by positivity)),?_⟩
  intro p n near inside
  have a := (abs_lt.mp (near.trans_le (min_le_left _ _))).1
  refine ⟨by linarith only [a],?_⟩
  by_cases off : (p:ℝ) = 1/2
  · let R := max T ((n:ℝ)/A)
    have rt : T ≤ R := le_max_left _ _
    have R0 := Tp.trans_le rt
    exact ⟨R,rt,by rw [off,sub_self,abs_zero]; positivity,
      (div_le_iff₀' Ap).mp (le_max_right _ _)⟩
  · have dp := abs_pos.mpr (sub_ne_zero.mpr off)
    have close := near.le.trans (min_le_right _ _)
    have bound := Real.rpow_le_rpow_of_nonpos dp (close.trans (min_le_right _ _))
      (by norm_num : -(4/3:ℝ) ≤ 0)
    rw [← Real.rpow_mul Tp.le,show (-(3/4:ℝ)) * (-(4/3:ℝ)) = 1 by norm_num,
      Real.rpow_one] at bound
    refine ⟨referenceRadius p,bound,?_,(inside.resolve_left off).trans
      (len p off (close.trans (min_le_left _ _)))⟩
    rw [referenceRadius,← Real.rpow_mul dp.le,
      show (-(4/3:ℝ)) * (-(3/4:ℝ)) = 1 by norm_num,Real.rpow_one]

theorem one_word_from_window {ε G ρ B b c d E K : ℝ} {free : Bool}
    (ep : 0 < ε) (upper : PublishedUpperProduct ε ρ G free) (Gp : 0 < G) (rp : 0 < ρ)
    (decay : PublishedMinorityRectangle ε B b) (Bp : 0 < B) (bp : 0 < b)
    (cp : 0 < c) (sharp : PowerOrder (fun R => Clock.weight (diskExit R)) c)
    (dp : 0 < d) (disk : Tendsto (fun r : ℝ => r^armExponent * diskProb r) atTop (𝓝 d))
    (Ep : 0 < E) (K1 : 1 ≤ K) (win : Window E K) : PublishedOneWord := by
  obtain ⟨C,Cp,cap⟩ := reference_length_upper cp Gp sharp upper
  obtain ⟨J,J1,raw⟩ := win.uniform Ep K1 1 zero_le_one
  have one : ∀ᶠ u : ℝ in atTop, d/2 ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ d+1 :=
    ((disk.eventually_const_lt (half_lt_self dp)).and (disk.eventually_lt_const
      (lt_add_one d))).mono fun _ h => ⟨h.1.le,h.2.le⟩
  have env := Pivotal.critical_envelope_from_two_sided_order (half_pos dp) one
  intro e pe _
  obtain ⟨m,mp,ratio⟩ := length_multiple_of_decay ep decay Bp bp pe
  let A := (m:ℝ)*C
  have Ap : 0 < A := mul_pos (Nat.cast_pos.mpr mp) Cp
  obtain ⟨a,q,k,U,geo⟩ := joint_geometry_from_disk_limit_and_four dp disk env zero_le_one J1 Ap raw
  obtain ⟨T,law⟩ := eventually_atTop.mp (geo.laws.and (eventually_gt_atTop 0))
  have Tp := (law T le_rfl).2
  have len (p : Bias) (off : (p:ℝ) ≠ 1/2) (near : |(p:ℝ)-1/2| ≤ ρ) :
      (nolinLength e p:ℝ) ≤ A * referenceRadius p := by
    refine (Nat.cast_le.mpr (ratio p off)).trans ?_
    rw [Nat.cast_mul,show A = (m:ℝ)*C from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cap p off near) (Nat.cast_nonneg _)
  obtain ⟨ν,vp,choose⟩ := marker_scale_choice Ap Tp rp len
  have kp := geo.lower_pos
  have Up := geo.upper_pos
  refine ⟨k/(2*U),2*U/k,ν,by positivity,by positivity,vp,?_⟩
  intro p n near big inside
  obtain ⟨p4,R,rt,delta,wide⟩ := choose p n near inside
  have below : ((n-1 : ℕ):ℝ) ≤ A * R := (Nat.cast_le.mpr (Nat.sub_le n 1)).trans wide
  have Rp := Tp.trans_le rt
  have inter := (law R rt).1
  have H := (inter p (by rw [one_mul]; exact delta)).2.2 0 (n-1) (by omega) below
  have pc := (inter critical (by rw [sub_self,abs_zero,one_mul]; positivity)).2.2 0
    (n-1) (by omega) below
  have result := one_marker_of_same_power (by omega) p4 kp Up H pc
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at result

#print axioms one_word_from_window
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
