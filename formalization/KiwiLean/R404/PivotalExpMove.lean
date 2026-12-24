import KiwiLean.R404.PivotalLogMove

/-! # The angular eigenfunction over one exploration block

The pathwise error is cubic in the block mesh times the inverse
angular separation. This includes the change in conformal radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real Set KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel KiwiLean.R398.Arm.Transform.Stop.Cardy

theorem exp_perturbation {x a b r : ℝ} (rp : 0 < r) (small : 10000*r ≤ 1)
    (linear : |a| ≤ 4*r) (quad : |b| ≤ 100*r^2) (error : |x-a-b| ≤ 100000*r^3) :
    |exp x - 1 - a - b - a^2/2| ≤ 110000*r^3 := by
  have rest : |x-a| ≤ 110*r^2 := by
    have q := abs_add_le (x-a-b) b
    rw [sub_add_cancel] at q
    linarith only [q,quad,error,mul_le_mul_of_nonneg_right small (sq_nonneg r)]
  have total : |x| ≤ 5*r := by
    have q := abs_add_le (x-a) a
    rw [sub_add_cancel] at q
    linarith only [q,rest,linear,mul_le_mul_of_nonneg_right small rp.le,rp]
  have e := Real.exp_bound (by linarith only [total,small,rp] : |x| ≤ 1) (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have square := mul_le_mul rest ((abs_add_le x a).trans (add_le_add total linear))
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at square
  obtain ⟨l,h⟩ := abs_le.mp e
  obtain ⟨m,n⟩ := abs_le.mp square
  obtain ⟨p,q⟩ := abs_le.mp error
  have cubic := pow_le_pow_left₀ (abs_nonneg x) total 3
  apply abs_le.mpr
  constructor <;> linarith only [l,h,m,n,p,q,cubic,show 0 < r^3 by positivity]

variable {L u : ℝ} {z y : Triple} {w t : ℝ}

theorem Wide.bounds (h : Wide L z) (pos : 1 ≤ L) :
    |k z| ≤ 2*L ∧ |cost z| ≤ 5*L^2 ∧ |motion z (field z)| ≤ 20*L^2 := by
  have lp := zero_lt_one.trans_le pos
  have a : |B z| ≤ 4*L := cot_bound pos (h.tip 0)
  have b : |C z| ≤ 4*L := cot_bound pos (h.tip 1)
  have c : |D z| ≤ 4*L := cot_bound pos (h.tip 2)
  have prod {x y : ℝ} (l : |x| ≤ 4*L) (r : |y| ≤ 4*L) : |x*y| ≤ 16*L^2 := by
    rw [abs_mul]
    exact (mul_le_mul l r (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have sqd {x : ℝ} (l : |x| ≤ 4*L) : x^2 ≤ 16*L^2 := by
    rw [sq]
    exact (le_abs_self _).trans (prod l l)
  have s := pow_le_pow_left₀ zero_le_one pos 2
  have nn := sq_nonneg (B z)
  have nn' := sq_nonneg (C z)
  have nn'' := sq_nonneg (D z)
  refine ⟨?_,?_,?_⟩
  · rw [k]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,
      (abs_le.mp b).1,(abs_le.mp b).2,(abs_le.mp c).1,(abs_le.mp c).2]
  · rw [cost,abs_of_pos (by positivity : 0 < (3+B z^2+C z^2+D z^2)/12)]
    linarith only [sqd a,sqd b,sqd c,s]
  rw [motion_field (h.apart pos)]
  obtain ⟨a₁,a₂⟩ := abs_le.mp (prod a b)
  obtain ⟨b₁,b₂⟩ := abs_le.mp (prod b c)
  obtain ⟨c₁,c₂⟩ := abs_le.mp (prod a c)
  apply abs_le.mpr
  constructor <;> linarith only [a₁,a₂,b₁,b₂,c₁,c₂,nn,nn',nn'',s,sqd a,sqd b,sqd c]

theorem ArcMove.expansion (h : ArcMove L u z y w t) (small : 10000*(L*u) ≤ 1)
    {p α : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (a0 : 0 ≤ α) (a3 : α ≤ 3) :
    |exp (α*t)*mass p y - mass p z - firstTip p z*w - secondTip p z*w^2/2 -
      (α*mass p z+transport p z)*t| ≤ 110000*L^3*u^3 := by
  have up := h.up
  have lp := zero_lt_one.trans_le h.pos
  have p' : |p| ≤ 1 := (abs_of_nonneg p0).le.trans p1
  let a := -(p*k z)*w
  let b := (α+p*motion z (field z))*t - p*cost z*w^2/2
  let x := α*t + p*(logMass y-logMass z)
  obtain ⟨k',cost',move⟩ := h.wide.bounds h.pos
  have wt := h.exit.bounds.1
  have wp := pow_le_pow_left₀ (abs_nonneg w) wt 2
  rw [sq_abs] at wp
  have t' : |t| ≤ 2*u^2 := (abs_of_nonneg h.tp).le.trans h.exit.bounds.2
  have lin : |a| ≤ 4*(L*u) := by
    rw [show a = -(p*k z)*w from rfl,abs_mul,abs_neg,abs_mul]
    apply (mul_le_mul (mul_le_mul p' k' (abs_nonneg _) zero_le_one) wt
      (abs_nonneg _) (by positivity)).trans_eq
    ring
  have quad : |b| ≤ 100*(L*u)^2 := by
    have q : |α+p*motion z (field z)| ≤ 23*L^2 := by
      have q := (abs_add_le α (p*motion z (field z)))
      rw [abs_mul,abs_of_nonneg a0] at q
      linarith only [q,mul_le_mul p' move (abs_nonneg _) zero_le_one,a3,
        pow_le_pow_left₀ zero_le_one h.pos 2]
    unfold b
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (sq_nonneg w)]
    linarith only [mul_le_mul q t' (abs_nonneg _) (by positivity),
      mul_le_mul (mul_le_mul p' cost' (abs_nonneg _) zero_le_one) wp
        (sq_nonneg _) (by positivity),show 0 < L^2*u^2 by positivity]
  have error : |x-a-b| ≤ 100000*(L*u)^3 := by
    have e := mul_le_mul p' h.log_expansion (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at e
    convert e using 1
    · congr 1
      unfold x a b
      ring
    ring
  have r := exp_perturbation (mul_pos lp up) small lin quad error
  have q := mul_le_mul (mass_le_one (h.wide.apart h.pos) p0) r (abs_nonneg _) zero_le_one
  rw [← abs_of_pos (mass_pos p z),← abs_mul,one_mul] at q
  have e : mass p z * exp x = exp (α*t) * mass p y := by
    unfold mass x
    rw [← exp_add,← exp_add]
    congr 1
    ring
  convert q using 1
  · congr 1
    unfold firstTip secondTip transport a b
    linear_combination -e
  ring

#print axioms ArcMove.expansion
end KiwiLean.R404.Triangular.PivotalAngle
