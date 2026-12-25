import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! An elementary lattice local limit extraction that is insensitive
to parity. A two-step gradient on individual integer masses is a
one-step gradient on adjacent PAIRS. Two weak interval probabilities
on a scale δσ then determine the local pair price, without a parity
assumption or a local CLT under the rare conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open Finset Filter Real
open scoped Topology

def paired (p:ℕ→ℝ) (j:ℕ):=p j+p (j+1)

theorem one_pair_step (p:ℕ→ℝ) (j:ℕ):paired p (j+1)-paired p j=p (j+2)-p j := by
  simp only [paired];ring

theorem pair_walk {p:ℕ→ℝ}{G:ℝ} (grad:∀j,|p (j+2)-p j|≤G) (n k:ℕ) :
    |paired p (n+k)-paired p n|≤(k:ℝ)*G :=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have H:=abs_add_le (paired p (n+k+1)-paired p (n+k)) (paired p (n+k)-paired p n)
    rw [sub_add_sub_cancel,one_pair_step] at H
    exact H.trans ((add_le_add (grad _) ih).trans_eq (by push_cast;ring))

def win (p:ℕ→ℝ) (n k:ℕ):=∑j∈range k,p (n+j)

theorem average_pair_exact (p:ℕ→ℝ) (n k:ℕ):
    (∑j∈range k,paired p (n+j))=win p n k+win p (n+1) k :=by
  simp only [paired,sum_add_distrib,win]
  congr 1;apply sum_congr rfl;intro i _;congr 1;omega

theorem average_error {p:ℕ→ℝ}{G:ℝ} (gp:0≤G) (grad:∀j,|p (j+2)-p j|≤G) (n k:ℕ) (kp:0<k) :
    |(win p n k+win p (n+1) k)/(k:ℝ)-paired p n| ≤ (k:ℝ)*G := by
  have K:0<(k:ℝ):=by exact_mod_cast kp
  have D:(win p n k+win p (n+1) k)/(k:ℝ)-paired p n=
       (∑j∈range k, (paired p (n+j)-paired p n))/(k:ℝ) :=by
    rw [←average_pair_exact,sum_sub_distrib];simp only [sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [D,abs_div,abs_of_pos K,div_le_iff₀ K]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun j hj=>(pair_walk grad n j).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (mem_range.mp hj).le : (j:ℝ)≤k) gp))).trans_eq
  simp;ring

/-- Two-scale convergence, with true interval averages. The stop count can
be any positive integer below δ·scale. The hₑ quantities are the sums of
two ordinary CDF increments multiplied by scale/window; they need not be
constructed from individual limiting atoms. -/
theorem local_pair_from_windows {I:Type*} {l:Filter I} {c C:ℝ} (cC:0≤C)
    (p:I→ℕ→ℝ) (n:I→ℕ) (s:I→ℝ) (h:I→ℝ) (sp:∀i,0<s i)
    (G:I→ℝ) (gp:∀i,0≤G i) (grad:∀i j,|p i (j+2)-p i j|≤G i)
    (bound:∀ᶠ i in l,s i^2*G i≤C)
    (k:ℝ→I→ℕ) (wp:∀δ:ℝ,0<δ→∀ᶠ i in l,0<k δ i ∧ (k δ i:ℝ)≤δ*s i)
    (F:ℝ→ℝ) (F0:Tendsto F (𝓝[>] 0) (𝓝 c))
    (W:∀δ:ℝ,0<δ→Tendsto (fun i=>s i*((win (p i) (n i) (k δ i)+win (p i) (n i+1) (k δ i))/(k δ i:ℝ))) l (𝓝 (F δ)))
    (tag:∀i,h i=s i*paired (p i) (n i)) : Tendsto h l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  have e3:0<ε/3:=by linarith
  have eC:0<ε/(3*(C+1)):=by positivity
  have near:∀ᶠ δ in 𝓝[>] (0:ℝ),dist (F δ) c<ε/3:=Metric.tendsto_nhds.mp F0 _ e3
  have pos : ∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ := self_mem_nhdsWithin
  obtain ⟨δ,pδ,small,close⟩:= (pos.and ((eventually_lt_nhds eC).filter_mono nhdsWithin_le_nhds |>.and near)).exists
  have pd:0<δ:=pδ
  filter_upwards [wp δ pd,bound,Metric.tendsto_nhds.mp (W δ pd) _ e3] with i hki gi wi
  let B:= (win (p i) (n i) (k δ i)+win (p i) (n i+1) (k δ i))/(k δ i:ℝ)
  have a:=average_error (gp i) (grad i) (n i) (k δ i) hki.1
  have bd:s i*((k δ i:ℝ)*G i) ≤ δ*C := by
    calc _ ≤ s i*((δ*s i)*G i) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hki.2 (gp i)) (sp i).le
         _ = δ*(s i^2*G i) :=by ring
         _ ≤ _ :=mul_le_mul_of_nonneg_left gi pd.le
  have err:dist (h i) (s i*B) ≤ δ*C :=by
    rw [tag,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos (sp i),abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left a (sp i).le).trans bd
  have small':δ*C<ε/3:=by
    have be:δ*(3*(C+1))<ε:=(lt_div_iff₀ (by positivity)).mp small
    nlinarith only [be,pd]
  have final:=dist_triangle (h i) (s i*B) c
  have last:=dist_triangle (s i*B) (F δ) c
  linarith only [final,last,err,small',wi,close]

#print axioms local_pair_from_windows
end KiwiLean.R007.PartitionSmooth
