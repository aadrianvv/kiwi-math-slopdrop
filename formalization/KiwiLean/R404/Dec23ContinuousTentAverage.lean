import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! Atomless deaveraging by a continuous tent rather than two hard
area cutoffs. The two sides of the lattice tent are paired so their
weights sum to one *term by term*. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real
open scoped Topology BigOperators Classical

def volumeTent (u:ℝ):ℝ:=max 0 (1-|u-1|)
def tentSlope (w i:ℕ):ℝ:=((i:ℝ)+1)/(w:ℝ)
def tentAverage (f:ℕ→ℝ)(n w:ℕ):ℝ:=
  (∑i∈range w,((tentSlope w i)*f (n+i+1)+(1-tentSlope w i)*f (n+w+i+1)))/(w:ℝ)

theorem volumeTent_cont:Continuous volumeTent:=
  continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs))

theorem volumeTent_zero {u:ℝ}(off:u≤0 ∨ 2≤u):volumeTent u=0:=by
  rcases off with lo|hi
  · rw [volumeTent,abs_of_nonpos (by linarith only [lo])];exact max_eq_left (by linarith)
  · rw [volumeTent,abs_of_nonneg (by linarith only [hi])];exact max_eq_left (by linarith)

theorem volumeTent_lipschitz (u v:ℝ):|volumeTent u-volumeTent v|≤|u-v|:=by
  unfold volumeTent
  have e:(1-|u-1|)-(1-|v-1|)= -(|u-1|-|v-1|):=by ring
  calc _ ≤ |(1-|u-1|)-(1-|v-1|)|:=by
          simpa only [max_comm (0:ℝ)] using abs_max_sub_max_le_abs (1-|u-1|) (1-|v-1|) 0
       _ ≤ _:=by
          rw [e,abs_neg]
          simpa only [show (u-1)-(v-1)=u-v by ring] using abs_abs_sub_abs_le_abs_sub (u-1) (v-1)

theorem left_right_tent (n:ℕ){i w:ℕ}(iw:i<w):
    volumeTent ((((n+i+1:ℕ):ℝ)-(n:ℝ))/(w:ℝ))=tentSlope w i ∧
    volumeTent ((((n+w+i+1:ℕ):ℝ)-(n:ℝ))/(w:ℝ))=1-tentSlope w i:=by
  have wp:0<(w:ℝ):=Nat.cast_pos.mpr (by omega)
  have a:0≤tentSlope w i:=div_nonneg (by positivity) wp.le
  have b:tentSlope w i≤1:=(div_le_one wp).mpr (by exact_mod_cast (show i+1≤w by omega))
  have L:(((n+i+1:ℕ):ℝ)-(n:ℝ))/(w:ℝ)=tentSlope w i:=by push_cast; dsimp only [tentSlope];congr 1;ring
  have R:(((n+w+i+1:ℕ):ℝ)-(n:ℝ))/(w:ℝ)=1+tentSlope w i:=by push_cast;dsimp only [tentSlope];field_simp [wp.ne'];ring
  rw [L,R]
  constructor
  · rw [volumeTent,abs_of_nonpos (by linarith only [b]),show 1- -(tentSlope w i-1)=tentSlope w i by ring,max_eq_right a]
  · rw [volumeTent,show 1+tentSlope w i-1=tentSlope w i by ring,abs_of_nonneg a,max_eq_right (sub_nonneg.mpr b)]

theorem tentAverage_error (f:ℕ→ℝ)(n w:ℕ){E:ℝ}(hp:0<w)
    (bounds:∀m:ℕ,n≤m→m≤n+2*w→|f m-f n|≤E):|tentAverage f n w-f n|≤E:=by
  let a:=tentSlope w
  have wp:0<(w:ℝ):=Nat.cast_pos.mpr hp
  have pair (i:ℕ)(hi:i∈range w):
       |a i*f (n+i+1)+(1-a i)*f (n+w+i+1)-f n|≤E:=by
    have iw:=mem_range.mp hi
    have lo:0≤a i:=div_nonneg (by positivity) wp.le
    have hi':a i≤1:=(div_le_one wp).mpr (by exact_mod_cast (show i+1≤w by omega))
    have L:=bounds (n+i+1) (by omega) (by omega)
    have R:=bounds (n+w+i+1) (by omega) (by omega)
    calc _ = |a i*(f (n+i+1)-f n)+(1-a i)*(f (n+w+i+1)-f n)|:=by congr 1;ring
         _ ≤ _:=abs_add_le _ _
         _ ≤ a i*E+(1-a i)*E:=by
           rw [abs_mul,abs_mul,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi')]
           exact add_le_add (mul_le_mul_of_nonneg_left L lo) (mul_le_mul_of_nonneg_left R (sub_nonneg.mpr hi'))
         _ = E:=by ring
  have eq:tentAverage f n w-f n=
    (∑i∈range w,(a i*f (n+i+1)+(1-a i)*f (n+w+i+1)-f n))/(w:ℝ):=by
    rw [tentAverage,sum_sub_distrib];simp only [sum_const,card_range,nsmul_eq_mul];field_simp [wp.ne'];rfl
  rw [eq,abs_div,abs_of_pos wp,div_le_iff₀ wp]
  calc _ ≤ _:=abs_sum_le_sum_abs ..
       _ ≤ ∑_i∈range w,E:=sum_le_sum pair
       _ = _:=by simp [mul_comm]

#print axioms volumeTent_lipschitz
#print axioms left_right_tent
#print axioms tentAverage_error
end KiwiLean.R404.Triangular.RecordCross
end
