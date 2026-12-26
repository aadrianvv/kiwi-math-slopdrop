import KiwiLean.R406.OrderTransfer
import KiwiLean.R406.OrderShift

/-! Order bounds from the width of the unobstructed sector. At a right
angle, if one half of the imaginary axis eventually has no one-points,
then the effective sector has width three half-turns. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

variable {g : ℂ → ℂ} {a : ℝ}

theorem wide_order (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t))
    (ha : Transfer.Wide a) (fin : ∃ c : ℝ, 0 < c ∧ OrderAtMost g c) :
    OrderAtMost g (sectorOrder a) := by
  have p : 0 < a := by linarith [ha.lo,pi_pos]
  have β : 0 < gap a := sub_pos.mpr ha.hi
  have rp : 0 < sectorOrder a := div_pos pi_pos (mul_pos (by norm_num) β)
  have e : sectorOrder a * gap a = π/2 := by unfold sectorOrder;field_simp
  apply order_of_eventual entire axis pair ha fin rp
  intro c hc
  apply Schottky.shifted_central rp e hc (b := 0) (by rwa [abs_zero]) entire (T := 0)
  intro z hz _
  rw [sub_zero,gap] at hz
  have H := abs_lt.mp hz
  constructor
  · intro h
    obtain ⟨t,tp,E⟩ := axis _ h
    exact Schottky.neg_direction (v:=0) tp (by rw [sub_zero];linarith)
      (by rwa [rot_zero,one_mul])
  intro h
  obtain ⟨t,tp,E|E⟩ := pair _ h
  · exact Schottky.neg_direction tp (abs_lt.mpr ⟨by linarith,by linarith⟩) E
  exact Schottky.neg_direction tp (abs_lt.mpr ⟨by linarith,by linarith⟩) E

lemma wide_right : Transfer.Wide (π/2) :=
  ⟨by linarith [pi_pos],by linarith [pi_pos]⟩

theorem right_order (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot (π/2)*t ∨ z = rot (-(π/2))*t))
    (fin : ∃ c : ℝ, 0 < c ∧ OrderAtMost g c) :
    OrderAtMost g 1 := by
  have H : sectorOrder (π/2) = 1 := by
    rw [sectorOrder,gap,show 2*(π-π/2) = π by ring,div_self pi_pos.ne']
  rw [←H]
  exact wide_order entire axis pair wide_right fin

lemma sign_gap {ξ : ℂ} (hξ : ξ ∈ ({Complex.I,-Complex.I} : Set ℂ)) :
    ∃ b : ℝ, |b| < 3*π/4 ∧ ∀ z : ℂ, |z.im-b| < 3*π/4 →
      |z.im| < π ∧ (rot (π/2) = ξ ∨ |z.im-π/2| < π) ∧
        (rot (-(π/2)) = ξ ∨ |z.im- -(π/2)| < π) := by
  have pi2 : rot (π/2) = Complex.I := by
    rw [rot,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]
  rcases hξ with rfl|h
  · refine ⟨-(π/4),abs_lt.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩,fun z hz => ?_⟩
    rw [abs_lt] at hz
    exact ⟨abs_lt.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩,Or.inl pi2,
      Or.inr (abs_lt.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)⟩
  refine ⟨π/4,abs_lt.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩,fun z hz => ?_⟩
  rw [abs_lt] at hz
  exact ⟨abs_lt.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩,
    Or.inr (abs_lt.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩),
    Or.inl (by rw [rot_neg,pi2,Complex.conj_I];exact (mem_singleton_iff.mp h).symm)⟩

theorem right_order_small (entire : Differentiable ℂ g)
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot (π/2)*t ∨ z = rot (-(π/2))*t))
    (fin : ∃ c : ℝ, 0 < c ∧ OrderAtMost g c)
    (omitRay : ∃ ξ ∈ ({Complex.I,-Complex.I} : Set ℂ), ∀ᶠ t : ℝ in atTop, g (ξ*t) ≠ 1) :
    OrderAtMost g (2/3) := by
  obtain ⟨ξ,hξ,O⟩ := omitRay
  obtain ⟨b,hb,P⟩ := sign_gap hξ
  obtain ⟨T,hT⟩ := eventually_atTop.1 (tendsto_exp_atTop.eventually O)
  apply order_of_eventual entire axis pair wide_right fin (by norm_num)
  intro c hc
  apply Schottky.shifted_central (by norm_num : (0:ℝ) < 2/3)
    (by ring : (2:ℝ)/3*(3*π/4) = π/2) hc hb entire (T := T)
  intro z hz tz
  obtain ⟨az,F,G⟩ := P z hz
  constructor
  · intro h
    obtain ⟨t,tp,E⟩ := axis _ h
    exact Schottky.neg_direction (v:=0) tp (by rwa [sub_zero])
      (by rwa [rot_zero,one_mul])
  intro h
  have N {s t : ℝ} (tp : 0 ≤ t) (E : -Complex.exp z = rot s*t)
      (A : rot s = ξ ∨ |z.im-s| < π) : False := by
    rcases A with A|A
    · have eq := congrArg (fun w : ℂ => ‖w‖) E
      rw [norm_neg,Complex.norm_exp,norm_mul,norm_rot,one_mul,Complex.norm_real,norm_eq_abs,
        abs_of_nonneg tp] at eq
      rw [E,A,←eq] at h
      exact hT _ tz h
    exact Schottky.neg_direction tp A E
  obtain ⟨t,tp,E|E⟩ := pair _ h
  · exact N tp E F
  exact N tp E G

#print axioms right_order
#print axioms right_order_small

end KiwiLean.R406
