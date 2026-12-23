import KiwiLean.R404.Dec23GPSMixedShell
import KiwiLean.R404.Dec23GPSDyadicPriceAlgebra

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
  let s:ℕ:=2^i;let t:ℕ:=2^j
  let S:=4*s
  let T:ℕ:=2^(j-3)
  have spos : 1≤s := Nat.one_le_pow _ _ (by decide)
  have Tpos : 1≤T := Nat.one_le_pow _ _ (by decide)
  have t8 : t=8*T := by
    change 2^j=8*2^(j-3)
    conv_lhs=>rw [show j=(j-3)+3 by omega,pow_add]
    omega
  have muls : 8*s≤T := by
    have H := Nat.pow_le_pow_right (by decide : 0<2) (show i+3≤j-3 by omega)
    rw [pow_add] at H; norm_num only [s,T,show (2:ℕ)^3=8 by decide,mul_comm (8:ℕ)] at H ⊢; exact H
  let set := armZone 0 s t
  let bad : PairEvent := {b | wildcard 0 s t b.1 b.2 ∧ ¬wildcard 0 S T b.1 (fun _=>false)}
  let mid := event S T
  have union : set⊆(Prod.fst ⁻¹' mid)∪bad := by
    intro b h
    by_cases st : wildcard 0 S T b.1 (fun _=>false)
    · exact Or.inl (dom (by dsimp [S];omega : 1≤S) (by dsimp [S];omega : S+1<T) b.1 st)
    · exact Or.inr ⟨h,st⟩
  let μ:=(siteLaw p).prod (siteLaw q)
  have price := fee (s:=s) (S:=S) (t:=t) (T:=T) le_rfl Tpos (by omega)
  have index (z : middleSites S T) : idx z∈Finset.Ico i j := by
    have x : z.val∈band 0 S T := (finite_band _ _ _).mem_toFinset.mp z.prop
    have range:=idx_control z
    have zlo : S<latticeDist 0 z := lt_of_not_ge x.2
    have zhi : latticeDist 0 z≤T := x.1
    refine Finset.mem_Ico.mpr ⟨?_,Nat.log_lt_of_lt_pow (by omega) (by omega : latticeDist 0 z<t)⟩
    by_contra! h
    have H := Nat.pow_le_pow_right (by decide : 0<2) h.le
    change 2^idx z≤s at H
    dsimp only [S] at zlo;omega

  let u:=rowBase c d i
  let X:=normRow c d p q
  let terms:=fun n=>(rowGamma c d i)^n*X 0 (n-3)*X i (n-3)*X (n+2) j
  have up:0<u:=zero_lt_one.trans_le (rowBase_bounds c1 cd i).1
  have cp:0<c:=zero_lt_one.trans_le c1;have dp:0<d:=cp.trans_le cd
  have x0 (b f:ℕ):0≤X b f:=zero_le_one.trans (le_max_left _ _)
  have g0:0≤rowGamma c d i:=by change 0≤4*c/(u*d);positivity
  have term0 (n:ℕ):0≤terms n:=mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg g0 _) (x0 _ _)) (x0 _ _)) (x0 _ _)
  have w0 (n:ℕ):0≤mixedWeight c d p q i j n:=by
    change 0≤q.val*(u^i/c^j)*d^8*(c/(u*d))^n*X 0 (n-3)*X i (n-3)*X (n+2) j
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (x0 _ _)) (x0 _ _)) (x0 _ _)
  have count (n:ℕ):25*4^n*mixedWeight c d p q i j n=(25*d^8*q.val*(u^i/c^j))*terms n:=by
    dsimp only [terms,mixedWeight,rowGamma,u,X]
    rw [show 4*c/(rowBase c d i*d)=4*(c/(rowBase c d i*d)) by ring,mul_pow]
    ring
  have zbd:μ.real bad≤(25*d^8*q.val*(u^i/c^j))*∑n∈Ico i j,terms n:=by
    apply (price.trans (Finset.sum_le_sum (fun z _=>mixed_weight c1 cd p q i j (idx z) z.val))).trans
    apply (dyadic_sum_on S T (Ico i j) index _ w0).trans_eq
    rw [Finset.mul_sum];exact Finset.sum_congr rfl fun n _=>count n
  have pre:μ.real (Prod.fst ⁻¹' mid)=(siteLaw p).real mid:=by
    rw [←Set.prod_univ,measureReal_prod_prod,probReal_univ,mul_one]
  have H:=((measureReal_mono (μ:=μ) union).trans (measureReal_union_le _ _)).trans (add_le_add (pre.le.trans static) zbd)
  have h:=mul_le_mul_of_nonneg_left H (show 0≤u^j/u^i by positivity)
  have S0:0≤∑n∈Ico i j,terms n:=Finset.sum_nonneg fun n _=>term0 _
  have qs:0≤q.val*(u/c)^j*(∑n∈Ico i j,terms n):=mul_nonneg (mul_nonneg q.property.1 (by positivity)) S0
  change max 1 (u^j/u^i*μ.real set)≤A+A*q.val*(u/c)^j*(∑n∈Ico i j,terms n)
  refine max_le (by linarith only [A0,mul_nonneg (zero_le_one.trans A0) qs]) ?_
  have eq:u^j/u^i*(A*(u^i/u^j)+(25*d^8*q.val*(u^i/c^j))*(∑n∈Ico i j,terms n))=
      A+(25*d^8)*(q.val*(u/c)^j*(∑n∈Ico i j,terms n)):=by rw [div_pow];field_simp <;> ring
  apply (h.trans_eq eq).trans
  linarith only [mul_le_mul_of_nonneg_right coef qs]

theorem mixed_normalized (event:ℕ→ℕ→Set Config)
    (dom:∀{S T:ℕ},1≤S→S+1<T→∀w,wildcard 0 S T w (fun _=>false)→w∈event S T)
    (c d A:ℝ) (p q:Bias) (fee:finiteFee p q) (c1:1≤c) (cd:c≤d) (gain:d*d<4*c) (A0:1≤A)
    (coef:25*d^8≤A) (short:d^5≤2*A)
    (static:∀i j,i+5<j→(siteLaw p).real (event (4*2^i) (2^(j-3)))≤A*((rowBase c d i)^i/(rowBase c d i)^j))
    (J:ℕ) (small:q.val*(4/d)^J*(2*A)^3≤4*c/(d*d)-1):
    ∀j≤J,∀i,normRow c d p q i j≤2*A:=by
  have cp:0<c:=zero_lt_one.trans_le c1
  have dp:0<d:=cp.trans_le cd
  have gp:1<4*c/(d*d):=(one_lt_div (mul_pos dp dp)).mpr gain
  have bg (i:ℕ):4*c/(d*d)≤rowGamma c d i:=by
    have B:=rowBase_bounds c1 cd i
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (zero_lt_one.trans_le B.1) dp) (mul_le_mul_of_nonneg_right B.2 dp.le)
  have beta:1≤4/d:=by apply (le_div_iff₀ dp).mpr;have H:=mul_le_mul_of_nonneg_left cd (show (0:ℝ)≤4 by norm_num);nlinarith only [gain,H,dp]
  refine GPSArms.two_power_bootstrap (normRow c d p q) (fun _ _=>zero_le_one.trans (le_max_left _ _))
    q.property.1 (zero_lt_one.trans_le A0) beta (sub_pos.mpr gp) (fun i=>rowBase c d i/c) (rowGamma c d)
    (fun i=>div_pos (zero_lt_one.trans_le (rowBase_bounds c1 cd i).1) cp) (fun i=>gp.trans_le (bg i))
    (fun i=>?_) (fun i=>sub_le_sub_right (bg i) 1) J small (fun i j near=>?_) ?_
  · have rp:0<rowBase c d i:=zero_lt_one.trans_le (rowBase_bounds c1 cd i).1
    unfold rowGamma;field_simp
  · exact (normalized_short _ (rowBase_bounds c1 cd i).1 _ _ near).trans ((pow_le_pow_left₀ (zero_lt_one.trans_le (rowBase_bounds c1 cd i).1).le (rowBase_bounds c1 cd i).2 5).trans short)
  · exact fun i j h=>mixed_recurrence event dom c d A p q fee c1 cd A0 coef i j h (static i j h)

#print axioms mixed_normalized
end KiwiLean.R404.Triangular.GPSLocal
