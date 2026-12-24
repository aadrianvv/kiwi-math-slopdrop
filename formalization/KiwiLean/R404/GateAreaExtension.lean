import KiwiLean.R404.GateLogarithmic
import KiwiLean.R404.SubcriticalSquares

/-! Localize the strong four-arm lower bound to an arbitrarily small
physical window. Above that window it suffices to retain the expected
number of good centres up to a constant factor. The area exponent two
is enough because the bias interpolation is logarithmic. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm RectPivotal
open OrdinaryArms.RectangleBlock
open scoped Classical

abbrev mass (p : Icc (0:ℝ) 1) (r : ℕ) : ℝ := (siteLaw p).real (cross r (4*r) (4*r))

def LocalLower : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ r : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 →
    (1/2-(p:ℝ)) * (r:ℝ)^(3/4:ℝ) ≤ b → a ≤ mass p r * (r:ℝ)^(5/4:ℝ)

def AreaExtension (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, t ≤ r → ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 →
    NoEarlier ε p (4*r+1) → mass p t * (t:ℝ)^2 ≤ C * (mass p r * (r:ℝ)^2)

/-- Passing all square tests through a diverging radius forces uniform
proximity to the critical bias. -/
theorem late_guard_near {ε : ℝ} (ep : 0 < ε) {η : ℝ} (ηp : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 →
      NoEarlier ε p (4*r+1) → 1/2-(p:ℝ) < η := by
  let q : Icc (0:ℝ) 1 := ⟨max 0 (1/2-η),le_max_left _ _,max_le zero_le_one (by linarith)⟩
  have qc : q < critical := max_lt (by norm_num : (0:ℝ) < 1/2) (by linarith)
  filter_upwards [subcritical_square_small qc ep,eventually_gt_atTop 0] with r fail rp p pc good
  by_contra! h
  have comp : minority p ≤ q := (min_le_left _ _).trans
    (show (p:ℝ) ≤ max 0 (1/2-η) from le_max_of_le_right (by linarith))
  exact good r (by omega) ⟨rp,(siteLaw_real_mono_of_increasing comp
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
    (upper_increasing (upper_horizontalRect 0 0 r r))).trans fail.le⟩

private theorem last_small_scale {T r : ℕ} (Tp : 0 < T) {δ b : ℝ} (dp : 0 < δ)
    (start : δ * (T:ℝ)^(3/4:ℝ) ≤ b) (stop : b < δ * (r:ℝ)^(3/4:ℝ)) :
    ∃ t : ℕ, T ≤ t ∧ t ≤ r ∧ δ * (t:ℝ)^(3/4:ℝ) ≤ b ∧
      b ≤ (2:ℝ)^(3/4:ℝ) * (δ * (t:ℝ)^(3/4:ℝ)) := by
  have found : ∃ t : ℕ, b < δ * (t:ℝ)^(3/4:ℝ) := ⟨r,stop⟩
  let n := Nat.find found
  have ne : b < δ * (n:ℝ)^(3/4:ℝ) := Nat.find_spec found
  have nr : n ≤ r := Nat.find_min' found stop
  have tn : T < n := by
    by_contra! h
    exact ne.not_ge ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Nat.cast_nonneg n) (Nat.cast_le.mpr h) (by norm_num)) dp.le).trans start)
  let t := n-1
  have below : t < n := by dsimp [t]; omega
  refine ⟨t,by dsimp [t]; omega,below.le.trans nr,le_of_not_gt (Nat.find_min found below),?_⟩
  have twice : (n:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast (show n ≤ 2*t by dsimp [t]; omega)
  have bound := Real.rpow_le_rpow (Nat.cast_nonneg n) twice (by norm_num : (0:ℝ) ≤ 3/4)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)] at bound
  exact ne.le.trans ((mul_le_mul_of_nonneg_left bound dp.le).trans_eq (by ring))

theorem reciprocal_of_extension {ε : ℝ} (ep : 0 < ε) (core : LocalLower)
    (grow : AreaExtension ε) : ReciprocalGate ε := by
  obtain ⟨a,b,ap,bp,small⟩ := core
  obtain ⟨C,Cp,area⟩ := grow
  obtain ⟨T,fromT⟩ := eventually_atTop.mp ((small.and area).and (eventually_gt_atTop 0))
  have Tp := (fromT T le_rfl).2
  have power := Real.rpow_pos_of_pos (Nat.cast_pos.mpr Tp : 0 < (T:ℝ)) (3/4:ℝ)
  let D := (2:ℝ)^(3/4:ℝ)
  have Dp : 0 < D := by unfold D; positivity
  refine ⟨min a (a*b/(D*C)),lt_min ap (by positivity),?_⟩
  filter_upwards [eventually_ge_atTop T,late_guard_near ep (div_pos bp power)]
    with r tr near p _ pc good
  let δ := 1/2-(p:ℝ)
  have dp : 0 < δ := sub_pos.mpr pc
  let F := mass p r * (r:ℝ)^(5/4:ℝ)
  have fn : 0 ≤ F := mul_nonneg measureReal_nonneg (by positivity)
  change min a _ ≤ F * (1 + δ*(r:ℝ)^(3/4:ℝ))
  by_cases localScale : δ * (r:ℝ)^(3/4:ℝ) ≤ b
  · have base : a ≤ F := (fromT r tr).1.1 p pc localScale
    exact (min_le_left _ _).trans (base.trans
      (le_mul_of_one_le_right fn (le_add_of_nonneg_right (by positivity))))
  obtain ⟨t,tt,hr,inside,wide⟩ := last_small_scale Tp dp
    ((le_div_iff₀ power).mp (near p pc good).le) (lt_of_not_ge localScale)
  have seed := (fromT t tt).1.1 p pc inside
  have spread := (fromT t tt).1.2 r hr p pc good
  have combine (u : ℕ) (hu : 0 < u) : (u:ℝ)^(5/4:ℝ) * (u:ℝ)^(3/4:ℝ) = (u:ℝ)^2 := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hu)]
    norm_num
  have key : a*b ≤ F * (δ*(r:ℝ)^(3/4:ℝ)) * (D*C) := by
    calc
      _ ≤ mass p t * (t:ℝ)^(5/4:ℝ) * (D * (δ*(t:ℝ)^(3/4:ℝ))) :=
        mul_le_mul seed wide bp.le (ap.le.trans seed)
      _ = D * δ * (mass p t * (t:ℝ)^2) := by rw [← combine t (Tp.trans_le tt)]; ring
      _ ≤ D * δ * (C * (mass p r * (r:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left spread (by positivity)
      _ = _ := by unfold F; rw [← combine r (Tp.trans_le tr)]; ring
  exact (min_le_right _ _).trans (((div_le_iff₀ (mul_pos Dp Cp)).mpr key).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) fn))

theorem gate_of_local_and_extension {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2)
    (core : LocalLower) (grow : AreaExtension ε) : GateLower ε :=
  lower_of_reciprocal ep eh (reciprocal_of_extension ep core grow)

#print axioms late_guard_near
#print axioms reciprocal_of_extension
#print axioms gate_of_local_and_extension
end KiwiLean.R404.Triangular.Nolin.Gates
