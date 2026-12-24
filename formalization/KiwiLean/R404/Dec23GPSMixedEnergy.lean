import KiwiLean.R404.Dec23GPSMixedShell
import KiwiLean.R404.Dec23GPSFiniteFeeLens
import KiwiLean.R404.Dec23GPSActualRowCount

/-! The physical finite three-zone fee with only a *fixed inner*
unmarked sharp arm bound plus a coarser all-inner-radii exponent. -/
noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def rowGamma (c d:ℝ) (i:ℕ):ℝ:=4*c/(rowBase c d i*d)

theorem mixed_recurrence (event:ℕ→ℕ→Set Config)
    (dom:∀{S T:ℕ},1≤S→S+1<T→∀w,wildcard 0 S T w (fun _=>false)→w∈event S T)
    (c d A:ℝ) (p q:Bias) (fee:finiteFee p q) (c1:1≤c) (cd:c≤d) (A0:1≤A)
    (coef:25*d^8≤A) (i j:ℕ) (wide:i+5<j)
    (static:(siteLaw p).real (event (4*2^i) (2^(j-3)))≤A*((rowBase c d i)^i/(rowBase c d i)^j)):
    normRow c d p q i j≤A+A*q.val*(rowBase c d i/c)^j*∑n∈Ico i j,
      (rowGamma c d i)^n*normRow c d p q 0 (n-3)*normRow c d p q i (n-3)*normRow c d p q (n+2) j:=by
  let u:=rowBase c d i
  let X:=normRow c d p q
  let terms:=fun n=>(rowGamma c d i)^n*X 0 (n-3)*X i (n-3)*X (n+2) j
  have up:0<u:=zero_lt_one.trans_le (rowBase_bounds c1 cd i).1
  have cp:0<c:=zero_lt_one.trans_le c1;have dp:0<d:=cp.trans_le cd
  have x0 (b f:ℕ):0≤X b f:=zero_le_one.trans (le_max_left _ _)
  have g0:0≤rowGamma c d i:=by change 0≤4*c/(u*d);positivity
  have term0 (n:ℕ):0≤terms n:=mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg g0 _) (x0 _ _)) (x0 _ _)) (x0 _ _)
  have q0:0≤q.val:=q.property.1
  have w0 (n:ℕ):0≤mixedWeight c d p q i j n:=by
    change 0≤q.val*(u^i/c^j)*d^8*(c/(u*d))^n*X 0 (n-3)*X i (n-3)*X (n+2) j
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (x0 _ _)) (x0 _ _)) (x0 _ _)
  have count (n:ℕ):25*4^n*mixedWeight c d p q i j n=(25*d^8*q.val*(u^i/c^j))*terms n:=by
    dsimp only [terms,mixedWeight,rowGamma,u,X]
    rw [show 4*c/(rowBase c d i*d)=4*(c/(rowBase c d i*d)) by ring,mul_pow]
    ring
  have counted:(∑n∈Ico i j,25*4^n*mixedWeight c d p q i j n)=(25*d^8*q.val*(u^i/c^j))*∑n∈Ico i j,terms n:=by
    rw [Finset.mul_sum];exact Finset.sum_congr rfl fun n _=>count n
  have H:((siteLaw p).prod (siteLaw q)).real (armZone 0 (2^i) (2^j))≤
      A*(u^i/u^j)+(25*d^8*q.val*(u^i/c^j))*∑n∈Ico i j,terms n:=
    (critical_row_count event dom p q fee i j wide _ w0 (fun n z=>mixed_weight c1 cd p q i j n z)).trans (add_le_add static counted.le)
  have h:=mul_le_mul_of_nonneg_left H (show 0≤u^j/u^i by positivity)
  have S0:0≤∑n∈Ico i j,terms n:=Finset.sum_nonneg fun n _=>term0 _
  have qs:0≤q.val*(u/c)^j*(∑n∈Ico i j,terms n):=mul_nonneg (mul_nonneg q.property.1 (by positivity)) S0
  change max 1 (u^j/u^i*((siteLaw p).prod (siteLaw q)).real (armZone 0 (2^i) (2^j)))≤A+A*q.val*(u/c)^j*(∑n∈Ico i j,terms n)
  refine max_le (by linarith only [A0,mul_nonneg (zero_le_one.trans A0) qs]) ?_
  have eq:u^j/u^i*(A*(u^i/u^j)+(25*d^8*q.val*(u^i/c^j))*(∑n∈Ico i j,terms n))=
      A+(25*d^8)*(q.val*(u/c)^j*(∑n∈Ico i j,terms n)):=by rw [div_pow];field_simp
  apply (h.trans_eq eq).trans
  linarith only [mul_le_mul_of_nonneg_right coef qs]


#print axioms mixed_recurrence
end KiwiLean.R404.Triangular.GPSLocal
