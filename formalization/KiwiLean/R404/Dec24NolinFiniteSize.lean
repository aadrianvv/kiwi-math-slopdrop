import KiwiLean.R404.Dec24NolinBlockDoubling
import KiwiLean.R404.Dec24ReferenceRectangleNear
import Mathlib.Data.Nat.Log

/-! No all-scale exponential tail is used below. One rare, ordinary
20:1 crossing at a single integer mesh scale suffices. Nolin (2008),
Lemma 37, pp. 56–57 (eqs. 7.20–7.22), Remark 38 (7.23). -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory
private theorem exponential_dyadic (p:Set.Icc (0:ℝ) 1) {L:ℕ}(lp:2≤L)
    (start:14400*prob p L≤Real.exp (-1)) (k:ℕ):
    14400 * prob p (2^k*L) ≤ Real.exp (-((2:ℝ)^k)):=by
  induction k with
  | zero => simpa only [pow_zero,one_mul] using start
  | succ k prev =>
    have large:2≤2^k*L:=lp.trans (Nat.le_mul_of_pos_left L (pow_pos (by decide) k))
    have step:=double_price p large
    rw [show 2^(k+1)*L=2*(2^k*L) by ring]
    calc
      _ ≤ 14400*(14400*(prob p (2^k*L))^2):=mul_le_mul_of_nonneg_left step (by norm_num)
      _ = (14400*prob p (2^k*L))*(14400*prob p (2^k*L)):=by ring
      _ ≤ Real.exp (-((2:ℝ)^k))*Real.exp (-((2:ℝ)^k)):=mul_le_mul prev prev
        (mul_nonneg (by norm_num) measureReal_nonneg) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add];congr 1;ring

theorem finite_size_exponential (p:Set.Icc (0:ℝ) 1) {L:ℕ}(lp:2≤L)
    (start:14400*prob p L≤Real.exp (-1)) {n:ℕ}(np:2≤n):
    (siteLaw p).real (relaxedHorizontal 0 0 n (20*n))≤
      Real.exp 1*Real.exp (-(1/2*((n:ℝ)/(L:ℝ)))):=by
  rw [←core_eq np]
  change prob p n ≤ _
  have lpos:0<(L:ℝ):=by exact_mod_cast (show 0<L by omega)
  by_cases small:n<L
  · have ss:(n:ℝ)/(L:ℝ)≤1:=(div_le_one lpos).mpr (by exact_mod_cast small.le)
    have h1:prob p n≤1:=measureReal_le_one
    rw [←Real.exp_add];exact h1.trans (Real.one_le_exp (by linarith only [ss]))
  have nl:L≤n:=by omega
  have lg:0<L:=by omega
  let k:=Nat.log 2 (n/L)
  have pd:1≤n/L:=(Nat.le_div_iff_mul_le lg).mpr (by simpa using nl)
  have kL:2^k*L≤n:=(Nat.le_div_iff_mul_le lg).mp (Nat.pow_log_le_self 2 (by omega:n/L≠0))
  have kn:n<2*(2^k*L):=by
    have H:=Nat.lt_pow_succ_log_self (by decide:1<(2:ℕ)) (n/L)
    have hh:n<2^(k+1)*L:=(Nat.div_lt_iff_lt_mul lg).mp H
    simpa only [pow_succ, Nat.mul_comm (2^k) 2,Nat.mul_assoc] using hh
  have ll:2≤2^k*L:=lp.trans (Nat.le_mul_of_pos_left L (pow_pos (by decide) k))
  have short:=between_price p ll kL kn.le
  have cost:=exponential_dyadic p lp start k
  have realL:(n:ℝ)/(L:ℝ)≤2*(2:ℝ)^k:=by
    apply (div_le_iff₀ lpos).mpr
    exact_mod_cast (show n≤2*2^k*L by simpa only [Nat.mul_assoc] using kn.le)
  calc
    _ ≤ 14400*prob p (2^k*L):=short.trans (mul_le_mul_of_nonneg_right (by norm_num) measureReal_nonneg)
    _ ≤ Real.exp (-((2:ℝ)^k)):=cost
    _ ≤ _ :=by rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [realL])

/-- The remaining ordinary RSW step is a one-scale, fixed-aspect
comparison: small probability of a square crossing implies a small
20:1 easy crossing at the SAME radius, not under rescaling. -/
def OneScaleRSW (ε:ℝ):Prop:=∀p:Bias,(p:ℝ)<1/2→∀L:ℕ,2≤L→
    (siteLaw p).real (relaxedHorizontal 0 0 L L)≤ε→
      14400*(siteLaw p).real (relaxedHorizontal 0 0 L (20*L))≤Real.exp (-1)

theorem tail_of_one_scale {ε:ℝ}(eh:ε<1)(one:OneScaleRSW ε):
    PublishedMinorityRectangle ε (Real.exp 1) (1/2):=by
  intro p ps n np
  let A:Set ℕ:={k|0<k ∧ (siteLaw (minority p)).real (relaxedHorizontal 0 0 k k)≤ε}
  have eq:nolinLength ε p=sInf A:=rfl
  by_cases ne:A.Nonempty
  · have mem: sInf A∈A:=Nat.sInf_mem ne
    have small:(siteLaw p).real (relaxedHorizontal 0 0 (nolinLength ε p) (nolinLength ε p))≤ε:=by
      have sm:(siteLaw (minority p)).real (relaxedHorizontal 0 0 (sInf A) (sInf A))≤ε:=mem.2
      simpa only [minority,ite_eq_left ps,eq] using sm
    have L:nolinLength ε p≠1:=by
      intro oneL
      rw [oneL] at small
      have U:relaxedHorizontal 0 0 1 1=univ:=by
        apply Set.eq_univ_of_forall
        intro ω
        refine ⟨(0,0),(1,0),rfl,by norm_num,by norm_num,by norm_num,Or.inl (Or.inl ⟨by norm_num,rfl⟩)⟩
      rw [U,probReal_univ] at small;linarith
    have pos:0<nolinLength ε p:=mem.1
    have lp:2≤nolinLength ε p:=by omega
    apply finite_size_exponential p lp _ np
    simpa only [prob,core_eq lp] using one p ps _ lp small
  · have hz:nolinLength ε p=0:=by rw [eq,Set.not_nonempty_iff_eq_empty.mp ne,Nat.sInf_empty]
    rw [hz];simp only [Nat.cast_zero,div_zero,mul_zero,neg_zero,Real.exp_zero,mul_one]
    exact measureReal_le_one.trans (Real.one_le_exp (by norm_num))

#print axioms finite_size_exponential
#print axioms tail_of_one_scale
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
end
