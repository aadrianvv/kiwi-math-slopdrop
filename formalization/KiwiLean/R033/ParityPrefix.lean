import KiwiLean.R033.DiscretePulse
import KiwiLean.R033.MaximalPath
/-! All real positions, not just integer samples. Within one successive
two-site cell the strict cumulative polynomial is a prefix of each
parity array. Its error against the true Brownian path is priced by both
array-wise maxima, at most two independent-marginal Gaussian letters,
and the actual cell oscillation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def paritySteps (n:ℕ)(q d:ℝ)(u:ℕ→ℝ)(y:ℝ):ℝ:=
  ∑j∈range n,atomStep (q+2*(j:ℝ)+d) (u j) y

theorem paritySteps_cell {n k:ℕ}(kn:k<n){q d r:ℝ}(d0:0≤d)(d1:d≤1)(r0:0≤r)(r2:r≤2)(u:ℕ→ℝ):
    paritySteps n q d u (q+2*(k:ℝ)+r)=pref u k+(if d<r then u k else 0):=by
  let h:=fun j:ℕ=>atomStep (q+2*(j:ℝ)+d) (u j) (q+2*(k:ℝ)+r)
  have tail:∑j∈Ico (k+1) n,h j=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    have le:(k:ℝ)+1≤j:=by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have neg:¬(q+2*(j:ℝ)+d<q+2*(k:ℝ)+r):=by linarith only [le,d0,r2]
    simp only [h,atomStep,ite_eq_right neg]
  have early:(∑j∈range k,h j)=pref u k:=by
    apply Finset.sum_congr rfl
    intro j hj
    have le:(j:ℝ)+1≤k:=by exact_mod_cast (Finset.mem_range.mp hj)
    have yes:q+2*(j:ℝ)+d<q+2*(k:ℝ)+r:=by linarith only [le,d1,r0]
    simp only [h,atomStep,ite_eq_left yes]
  have center:h k=(if d<r then u k else 0):=by
    unfold h atomStep
    have V:(q+2*(k:ℝ)+d<q+2*(k:ℝ)+r) ↔ d<r:=by constructor <;>intro e <;>linarith only [e]
    simp only [V]
  change (∑j∈range n,h j)=_
  rw [←sum_range_add_sum_Ico h (show k+1≤n from kn),tail,add_zero,sum_range_succ,early,center]

theorem partial_parity_gap {n k:ℕ}(kn:k<n){r d:ℝ}(u g:ℕ→ℝ):
    |pref u k+(if d<r then u k else 0)-pref g k|≤runAbs (fun j=>u j-g j) n+|g k|:=by
  have E(i:ℕ):pref (fun j=>u j-g j) i=pref u i-pref g i:=Finset.sum_sub_distrib ..
  by_cases h:d<r
  · rw [ite_eq_left h,←pref_succ]
    have eq:pref u (k+1)-pref g k=pref (fun j=>u j-g j) (k+1)+g k:=by rw [E,pref_succ g];ring
    rw [eq]
    exact (abs_add_le ..).trans (add_le_add (pref_le_runAbs _ kn) (le_refl _))
  · rw [ite_eq_right h,add_zero,←E]
    exact (pref_le_runAbs _ kn.le).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem parity_grid_exact (u v:ℕ→ℝ)(W:ℝ→ℝ)(s:ℝ){n:ℕ}(init:W 0=0)
    (mesh:∀j,j<n→W (2*((j:ℝ)+1))-W (2*(j:ℝ))=u j+s*v j):
    ∀k,k≤n→W (2*(k:ℝ))=pref u k+s*pref v k:=by
  intro k
  induction k with
  | zero=>intro _;simp [pref,init]
  | succ k ih=>
    intro kn
    have prev:=ih (Nat.le_of_succ_le kn)
    have inc:=mesh k kn
    rw [Nat.cast_succ,pref_succ,pref_succ]
    linarith only [prev,inc]

theorem paired_cell_primitive_gap (u v g f:ℕ→ℝ)(W:ℝ→ℝ){n k:ℕ}(kn:k<n)
    (s:ℝ)(hs:|s|≤1)(q:ℝ){r:ℝ}(r0:0≤r)(r2:r≤2)(init:W 0=0)
    (mesh:∀j,j<n→W (2*((j:ℝ)+1))-W (2*(j:ℝ))=g j+s*f j):
    |(paritySteps n q 0 u (q+2*(k:ℝ)+r)+s*paritySteps n q 1 v (q+2*(k:ℝ)+r))-W (2*(k:ℝ)+r)|
    ≤runAbs (fun j=>u j-g j) n+runAbs (fun j=>v j-f j) n+|g k|+|f k|+
        |W (2*(k:ℝ)+r)-W (2*(k:ℝ))|:=by
  rw [paritySteps_cell kn (d:=0) le_rfl (by norm_num) r0 r2,paritySteps_cell kn (d:=1) (by norm_num) le_rfl r0 r2]
  let a:=pref u k+(if 0<r then u k else 0)-pref g k
  let b:=pref v k+(if 1<r then v k else 0)-pref f k
  let z:=W (2*(k:ℝ)+r)-W (2*(k:ℝ))
  have ee:(pref u k+(if 0<r then u k else 0)+s*(pref v k+(if 1<r then v k else 0)))-W (2*(k:ℝ)+r)=a+s*b-z:=by
    dsimp only [a,b,z]
    rw [parity_grid_exact g f W s init mesh k kn.le]
    ring
  rw [ee]
  have m:|s*b|≤|b|:=by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) hs
  have be:=partial_parity_gap (d:=1) (r:=r) kn v f
  have ae:=partial_parity_gap (d:=0) (r:=r) kn u g
  have H:=abs_sub (a+s*b) z
  have L:=abs_add_le a (s*b)
  change |a|≤_ at ae
  change |b|≤_ at be
  change |a+s*b-z|≤_+|z|
  linarith only [H,L,m,ae,be]
#print axioms paired_cell_primitive_gap
end KiwiLean.R033
