import KiwiLean.R404.Dec23GPSDyadicWeights
import KiwiLean.R404.Dec23GPSTwoPowerBootstrap

/-! The three physical zones now receive their actual distinct unmarked
exponents: the activated second pivot has microscopic inner radius, the
old-origin inner zone sees the current row, and the outer annulus only
needs the coarser radius-ratio bound. The first four shells still receive
a true two-zone estimate. -/
noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def rowBase (c d:ℝ) (i:ℕ):ℝ:=if i=0 then d else c
def normRow (c d:ℝ) (p q:Bias) (i j:ℕ):ℝ:=normalized (rowBase c d i) p q i j
def mixedWeight (c d:ℝ) (p q:Bias) (i j n:ℕ):ℝ:=
  let u:=rowBase c d i
  q.val*(u^i/c^j)*(d^8)*((c/(u*d))^n)*normRow c d p q 0 (n-3)*normRow c d p q i (n-3)*normRow c d p q (n+2) j

theorem rowBase_bounds {c d:ℝ} (one:1≤c) (cd:c≤d) (i:ℕ):1≤rowBase c d i ∧ rowBase c d i≤d:=by
  by_cases z:i=0
  · rw [rowBase,ite_eq_left z];exact ⟨one.trans cd,le_rfl⟩
  · rw [rowBase,ite_eq_right z];exact ⟨one,cd⟩

theorem mixed_weight {c d:ℝ} (one:1≤c) (cd:c≤d) (p q:Bias) (i j n:ℕ) (x:Site):
    shellFee p q x (2^n) (2^i) (2^j)≤mixedWeight c d p q i j n:=by
  let u:=rowBase c d i
  let X:=normRow c d p q
  have B:=rowBase_bounds one cd i
  have c0:0<c:=zero_lt_one.trans_le one
  have d1:1≤d:=one.trans cd
  have d0:0<d:=zero_lt_one.trans_le d1
  have u1:1≤u:=B.1
  have ud:u≤d:=B.2
  have u0:0<u:=zero_lt_one.trans_le u1
  have ge (v w:ℕ):1≤X v w:=le_max_left _ _
  have g0 (v w:ℕ):0≤X v w:=zero_le_one.trans (ge _ _)
  have f:4*2^n=2^(n+2):=by rw [pow_add,mul_comm];rfl
  have U (v w:ℕ):dyadic p q v w≤((rowBase c d v)^v/(rowBase c d v)^w)*X v w:=
    dyadic_bound _ p q (zero_lt_one.trans_le (rowBase_bounds one cd v).1) v w
  have outer:dyadic p q (n+2) j≤(c^(n+2)/c^j)*X (n+2) j:=by
    simpa only [rowBase,show n+2≠0 by omega,ite_false] using U (n+2) j
  have sh:0≤dyadic p q i (n-3):=measureReal_nonneg
  have kA:0≤u^i/u^(n-3)*X i (n-3):=mul_nonneg (by positivity) (g0 _ _)
  have kB:0≤(1/d^(n-3))*X 0 (n-3):=mul_nonneg (by positivity) (g0 _ _)
  have co:0≤c^(n+2)/c^j*X (n+2) j:=mul_nonneg (by positivity) (g0 _ _)
  change _≤q.val*(u^i/c^j)*d^8*(c/(u*d))^n*X 0 (n-3)*X i (n-3)*X (n+2) j
  by_cases cut:16≤2^n
  · have hn:3≤n:=by by_contra! h;interval_cases n <;> norm_num at cut
    have H:(2:ℕ)^n/8=2^(n-3):=by
      conv_lhs=>rw [show n=(n-3)+3 by omega,pow_add]
      exact Nat.mul_div_cancel _ (by decide)
    have hpos:1≤(2:ℕ)^(n-3):=Nat.one_le_pow _ _ (by decide)
    rw [shellFee,ite_eq_left cut,H,f,armZone_price p q 0]
    change q.val*dyadic p q i (n-3)*_*dyadic p q (n+2) j≤_
    have self:= (raw_center p q x _ hpos).trans (dyadic_bound d p q d0 0 (n-3))
    have M:((siteLaw p).prod (siteLaw q)).real (armZone x 0 (2^(n-3)))≤(1/d^(n-3))*X 0 (n-3):=by simpa only [pow_zero,X,normRow,rowBase,ite_true] using self
    have bounds:=mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (U i (n-3)) q.property.1) M measureReal_nonneg (mul_nonneg q.property.1 kA)) outer measureReal_nonneg (mul_nonneg (mul_nonneg q.property.1 kA) kB)
    apply bounds.trans
    have up:u^(n-3)*u^3=u^n:=by rw [←pow_add,Nat.sub_add_cancel hn]
    have dp:d^(n-3)*d^3=d^n:=by rw [←pow_add,Nat.sub_add_cancel hn]
    have constant:u^3*d^3*c^2≤d^8:=by
      calc _ ≤ d^3*d^3*d^2:=by gcongr
           _ = _:=by ring
    let V:=q.val*(u^i/c^j)*(c/(u*d))^n*X 0 (n-3)*X i (n-3)*X (n+2) j
    have V0:0≤V:=by dsimp only [V];exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (g0 _ _)) (g0 _ _)) (g0 _ _)
    change q.val*(u^i/u^(n-3)*X i (n-3))*(1/d^(n-3)*X 0 (n-3))*(c^(n+2)/c^j*X (n+2) j)≤_
    calc _ = (u^3*d^3*c^2)*V:=by dsimp [V];rw [pow_add,div_pow,mul_pow,←up,←dp];field_simp <;> ring
         _ ≤ d^8*V:=mul_le_mul_of_nonneg_right constant V0
         _ = _:=by dsimp [V];ring
  · have n3:n≤3:=by by_contra! h;exact cut (Nat.pow_le_pow_right (by decide:0<2) h : (2:ℕ)^4 ≤ 2^n)
    rw [shellFee,ite_eq_right cut,f,armZone_price p q 0]
    change q.val*dyadic p q (n+2) j≤_
    have small:c^2*(u*d)^n≤d^8:=by
      calc _ ≤ d^2*(d*d)^n:=by gcongr
           _ = d^(2+2*n):=by rw [pow_add,pow_mul,pow_two]
           _ ≤ d^8:=pow_le_pow_right₀ d1 (by omega)
    have shape:c^(n+2)/c^j≤(u^i/c^j)*d^8*(c/(u*d))^n:=by
      have h:=small.trans (le_mul_of_one_le_left (pow_nonneg d0.le 8) (one_le_pow₀ u1 :1≤u^i))
      rw [pow_add,div_pow]
      calc _ = (c^n/(c^j*(u*d)^n))*(c^2*(u*d)^n):=by field_simp
           _ ≤ (c^n/(c^j*(u*d)^n))*(u^i*d^8):=mul_le_mul_of_nonneg_left h (by positivity)
           _ = _:=by ring
    have first:=(mul_le_mul_of_nonneg_left (outer.trans (mul_le_mul_of_nonneg_right shape (g0 _ _))) q.property.1)
    have H:=one_le_mul_of_one_le_of_one_le (ge 0 (n-3)) (ge i (n-3))
    have buff:=mul_le_mul_of_nonneg_left H (mul_nonneg (mul_nonneg q.property.1 (by positivity : 0≤(u^i/c^j)*d^8*(c/(u*d))^n)) (g0 (n+2) j))
    apply first.trans
    linarith only [buff]

#print axioms mixed_weight
end KiwiLean.R404.Triangular.GPSLocal
