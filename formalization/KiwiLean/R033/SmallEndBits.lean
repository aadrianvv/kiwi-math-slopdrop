import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Anti-concentration of an interval minimum for the discrete-coefficient
small endpoint (§4). A uniformly random subset represents the fair bits
after all other coefficients and both potential values have been exposed.
This is the ordinary (unconditioned) estimate, not the conditioned transfer. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Set Real
def bitValue {ι:Type*} (base:ℝ→ℝ) (incr:ι→ℝ→ℝ) (s:Finset ι) (x:ℝ):ℝ:=
  base x+∑i∈s,incr i x
def nearMin {ι:Type*} [Fintype ι] [DecidableEq ι] (base:ℝ→ℝ) (incr:ι→ℝ→ℝ)
    (I:Set ℝ) (δ:ℝ): Finset (Finset ι) := by
  classical
  exact univ.filter (fun s=> (∀x∈I,-δ≤bitValue base incr s x) ∧ ∃x∈I, bitValue base incr s x≤δ)

theorem nearMin_sperner {ι:Type*} [Fintype ι] [DecidableEq ι] (base:ℝ→ℝ)
    (incr:ι→ℝ→ℝ) (I:Set ℝ) {δ:ℝ} (hd:0≤δ) (gap:∀i x,x∈I→2*δ < incr i x):
    (nearMin base incr I δ).card ≤ (Fintype.card ι).choose (Fintype.card ι/2):=by
  classical
  apply IsAntichain.sperner
  intro s hs t ht ne st
  obtain ⟨j,hjt,hjs⟩:=Finset.exists_of_ssubset (lt_of_le_of_ne st ne)
  have f:=(Finset.mem_filter.mp (show s∈nearMin base incr I δ from hs)).2
  have g:=(Finset.mem_filter.mp (show t∈nearMin base incr I δ from ht)).2
  obtain ⟨x,hx,upper⟩:=g.2
  have lower:=f.1 x hx
  have sj:insert j s⊆t:=Finset.insert_subset hjt st
  have m:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>incr i x) sj
    (fun i _ _=>le_of_lt (by linarith only [gap i x hx,hd]))
  rw [sum_insert hjs] at m
  unfold bitValue at upper lower
  linarith only [gap j x hx,m,lower,upper]

/-- Every exposed selected even monomial pushes *both* sign charts upwards. -/
theorem even_monomial_nearMin {ι:Type*} [Fintype ι] [DecidableEq ι] (base:ℝ→ℝ) (I:Set ℝ)
    (j:ι→ℕ) (g:ι→ℝ) (N:ℕ) {d a δ:ℝ} (dd:0≤d) (d1:d≤1) (da:∀x∈I,d≤|x|)
    (aa:0≤a) (low:∀i,a≤g i) (deg:∀i,2*j i≤N) (hd:0≤δ) (G:2*δ<a*d^N):
    (nearMin base (fun i x=>g i*x^(2*j i)) I δ).card ≤ (Fintype.card ι).choose (Fintype.card ι/2) := by
  apply nearMin_sperner _ _ _ hd
  intro i x hx
  have p:d^N≤|x|^(2*j i):=(pow_le_pow_of_le_one dd d1 (deg i)).trans
    (pow_le_pow_left₀ dd (da _ hx) _)
  have hp:0≤x^(2*j i):=by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _
  rw [pow_abs,abs_of_nonneg hp] at p
  exact G.trans_le (mul_le_mul (low i) p (pow_nonneg dd _) (aa.trans (low i)))

def centralMass (m:ℕ):ℝ:=(Nat.centralBinom m:ℝ)/(4:ℝ)^m
theorem centralMass_step (m:ℕ):centralMass (m+1)=((2*(m:ℝ)+1)/(2*((m:ℝ)+1)))*centralMass m:= by
  have h:=Nat.succ_mul_centralBinom_succ m
  have E:((m:ℝ)+1)*(Nat.centralBinom (m+1):ℝ)=2*(2*(m:ℝ)+1)*(Nat.centralBinom m:ℝ):=by exact_mod_cast h
  unfold centralMass
  rw [pow_succ]
  field_simp
  nlinarith only [E]

theorem centralMass_sq (m:ℕ):centralMass m^2*((m:ℝ)+1)≤1:=by
  induction m with
  | zero=>norm_num [centralMass]
  | succ k h=>
    have H:((2*(k:ℝ)+1)/(2*((k:ℝ)+1)))^2*((k:ℝ)+2)≤(k:ℝ)+1:=by
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) k]
    calc
      centralMass (k+1)^2*(((k+1:ℕ):ℝ)+1)=centralMass k^2*(((2*(k:ℝ)+1)/(2*((k:ℝ)+1)))^2*((k:ℝ)+2)):=by
        rw [centralMass_step,Nat.cast_add_one];ring
      _≤centralMass k^2*((k:ℝ)+1):=mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _≤1:=h

theorem centralMass_sqrt (m:ℕ):centralMass m≤1/√((m:ℝ)+1):=by
  have z:0≤centralMass m:=by dsimp [centralMass];positivity
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).2
  apply (sq_le_sq₀ (mul_nonneg z (sqrt_nonneg _)) zero_le_one).1
  simpa only [one_pow,mul_pow,Real.sq_sqrt (show 0≤(m:ℝ)+1 by positivity)] using centralMass_sq m

theorem nearMin_uniform_bound (m:ℕ) (base:ℝ→ℝ) (incr:Fin (2*m)→ℝ→ℝ) (I:Set ℝ)
    {δ:ℝ} (hd:0≤δ) (gap:∀i x,x∈I→2*δ < incr i x):
    ((nearMin base incr I δ).card:ℝ)/(2:ℝ)^(2*m) ≤ 1/√((m:ℝ)+1) := by
  have B:=nearMin_sperner base incr I hd gap
  simp only [Fintype.card_fin,Nat.mul_div_cancel_left _ (by decide : 0<2)] at B
  apply le_trans _ (centralMass_sqrt m)
  unfold centralMass
  rw [pow_mul,show (2:ℝ)^2=4 by norm_num]
  exact div_le_div_of_nonneg_right (by exact_mod_cast B) (by positivity)

#print axioms even_monomial_nearMin
#print axioms nearMin_uniform_bound
end KiwiLean.R033
