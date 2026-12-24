import KiwiLean.R404.PivotalGenerator

/-! # Choosing the next marked corner to explore

A cyclic relabelling keeps the angular weight fixed. At a tip with
maximal absolute logarithmic derivative, a small angular weight forces
a large derivative. This compensates for the angular singularities of
the radial equation.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real KiwiLean.R398.Arm.Transform.Stop.Cardy

def turn (z : Triple) : Triple := ![z 1-z 0,z 2-z 0,2*π-z 0]

theorem turn_four (z : Triple) : turn (turn (turn (turn z))) = z := by
  ext i
  fin_cases i <;> simp [turn]
  ring

theorem turn₀ (z : Triple) : turn z 0 = z 1-z 0 := rfl
theorem turn₁ (z : Triple) : turn z 1 = z 2-z 0 := rfl
theorem turn₂ (z : Triple) : turn z 2 = 2*π-z 0 := rfl

theorem chord_turn (x : ℝ) : chord (2*π-x) = chord x := by
  unfold chord
  rw [show (2*π-x)/2 = π-x/2 by ring,sin_pi_sub]

theorem slope_turn (x : ℝ) : slope (2*π-x) = -slope x := by
  unfold slope
  rw [show (2*π-x)/2 = π-x/2 by ring]
  simp [cot_eq_cos_div_sin,neg_div]

theorem Apart.turn {z : Triple} (h : Apart z) : Apart (PivotalAngle.turn z) := by
  constructor <;> simp only [turn₀,turn₁,turn₂,sub_sub_sub_cancel_right,chord_turn]
  exact h.first
  exact h.outer
  exact h.left
  exact h.last
  exact h.right
  exact h.middle

theorem mass_turn (p : ℝ) (z : Triple) : mass p (turn z) = mass p z := by
  simp only [turn₀,turn₁,turn₂,mass,logMass,logChord,sub_sub_sub_cancel_right,chord_turn]
  ring_nf

def maximal (z : Triple) : Prop :=
  k (turn z)^2 ≤ k z^2 ∧ k (turn (turn z))^2 ≤ k z^2 ∧ k (turn (turn (turn z)))^2 ≤ k z^2

theorem maximal_turn (z : Triple) :
    maximal z ∨ maximal (turn z) ∨ maximal (turn (turn z)) ∨ maximal (turn (turn (turn z))) := by
  unfold maximal
  simp only [turn_four]
  rcases le_total (k z^2) (k (turn z)^2) with a|a <;>
    rcases le_total (k (turn (turn z))^2) (k (turn (turn (turn z)))^2) with b|b
  · rcases le_total (k (turn z)^2) (k (turn (turn (turn z)))^2) with c|c
    · exact .inr (.inr (.inr ⟨a.trans c,c,b⟩))
    · exact .inr (.inl ⟨b.trans c,c,a⟩)
  · rcases le_total (k (turn z)^2) (k (turn (turn z))^2) with c|c
    · exact .inr (.inr (.inl ⟨b,a.trans c,c⟩))
    · exact .inr (.inl ⟨c,b.trans c,a⟩)
  · rcases le_total (k z^2) (k (turn (turn (turn z)))^2) with c|c
    · exact .inr (.inr (.inr ⟨c,a.trans c,b⟩))
    · exact .inl ⟨a,b.trans c,c⟩
  rcases le_total (k z^2) (k (turn (turn z))^2) with c|c
  · exact .inr (.inr (.inl ⟨b,c,a.trans c⟩))
  exact .inl ⟨a,c,b.trans c⟩

def spread (z : Triple) :=
  slope (z 0)^2+slope (z 1)^2+slope (z 2)^2+slope (z 1-z 0)^2+
  slope (z 2-z 1)^2+slope (z 2-z 0)^2

theorem variation {z : Triple} (h : Apart z) :
    18*(k z^2+k (turn z)^2+k (turn (turn z))^2+k (turn (turn (turn z)))^2) = spread z - 4 := by
  have ab := chord_identity h.left h.middle h.first
  have bc := chord_identity h.middle h.right h.last
  have ac := chord_identity h.left h.right h.outer
  have de := chord_identity h.first h.outer
    (by simpa only [sub_sub_sub_cancel_right] using h.last)
  rw [sub_sub_sub_cancel_right] at de
  change 18*(((slope (z 0)+slope (z 1)+slope (z 2))/6)^2 +
    ((slope (turn z 0)+slope (turn z 1)+slope (turn z 2))/6)^2 +
    ((slope (turn (turn z) 0)+slope (turn (turn z) 1)+slope (turn (turn z) 2))/6)^2 +
    ((slope (turn (turn (turn z)) 0)+slope (turn (turn (turn z)) 1)+
      slope (turn (turn (turn z)) 2))/6)^2) = _
  simp only [turn₀,turn₁,turn₂,spread,
    sub_sub_sub_cancel_right,slope_turn]
  rw [show 2*π-(z 1-z 0)-(z 2-z 1) = 2*π-(z 2-z 0) by ring,slope_turn]
  linear_combination ab+bc+ac+de

theorem spread_maximal {z : Triple} (h : Apart z) (m : maximal z) :
    spread z ≤ 72*k z^2+4 := by
  linarith only [variation h,m.1,m.2.1,m.2.2]

theorem chord_lower {a x : ℝ} (xp : 0 < chord x) (le : slope x ^ 2 ≤ a) :
    0 ≤ log (a+1) + 2*logChord x := by
  have p := (sq_nonneg _).trans le
  have e : (slope x ^ 2+1)*chord x ^ 2 = 1 := by
    unfold slope chord
    unfold chord at xp
    rw [cot_eq_cos_div_sin,div_pow,add_mul,div_mul_cancel₀ _ (by positivity),one_mul,
      add_comm,sin_sq_add_cos_sq]
  have lt := log_nonneg (e.symm.le.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left le 1) (sq_nonneg (chord x))))
  rw [log_mul (by positivity) (by positivity),log_pow] at lt
  simpa only [Nat.cast_ofNat,logChord] using lt

theorem spread_weight {z : Triple} (h : Apart z) :
    1 ≤ (spread z + 1)*mass 1 z := by
  have bounds : slope (z 0)^2 ≤ spread z ∧ slope (z 1)^2 ≤ spread z ∧
      slope (z 2)^2 ≤ spread z ∧ slope (z 1-z 0)^2 ≤ spread z ∧
      slope (z 2-z 1)^2 ≤ spread z ∧ slope (z 2-z 0)^2 ≤ spread z := by
    unfold spread
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [sq_nonneg (slope (z 0)),sq_nonneg (slope (z 1)),sq_nonneg (slope (z 2)),
        sq_nonneg (slope (z 1-z 0)),sq_nonneg (slope (z 2-z 1)),sq_nonneg (slope (z 2-z 0))]
  obtain ⟨a,b,c,d,e,f⟩ := bounds
  have p := (sq_nonneg _).trans a
  have m := mass_pos 1 z
  apply (log_nonneg_iff (by positivity : 0 < (spread z+1)*mass 1 z)).mp
  rw [log_mul (by positivity) m.ne',mass,log_exp,one_mul,logMass]
  linarith only [chord_lower h.left a,chord_lower h.middle b,chord_lower h.right c,
    chord_lower h.first d,chord_lower h.last e,chord_lower h.outer f]

theorem weight_gradient {z : Triple} (h : Apart z) (m : maximal z) :
    1 ≤ (72*k z^2+5)*mass 1 z := by
  apply (spread_weight h).trans (mul_le_mul_of_nonneg_right _ (mass_pos 1 z).le)
  linarith only [spread_maximal h m]

#print axioms variation
#print axioms weight_gradient
end KiwiLean.R404.Triangular.PivotalAngle
