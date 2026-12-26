import KiwiLean.R033.PhysicalShiftedNegativeAdvance
import KiwiLean.R033.PhysicalResampledDriftPositive
import KiwiLean.R033.SpliceClockSign
/-! All real arguments after actual two-ended replacement for the
negative-oriented nonzero-mean Kac law. Negative arguments use the
retained centered negative tests; positive arguments use auxiliary drift
and the actual old prefix maxima. No random source or symmetry premise
is introduced at the splice. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset Real

theorem kac_neg_stream (n:ℕ)(v:ℕ→ℝ)(x:ℝ):
    (kac n (fun j=> -v j)).eval x= - (kac n v).eval x:=by simp only [kac_eval,neg_mul,sum_neg_distrib]

theorem runAbs_neg_stream (u:ℕ→ℝ)(H:ℕ):runAbs (fun j=> -u j) H=runAbs u H:=by
  induction H with
  | zero=>rfl
  | succ k ih=>
    have P:pref (fun j=> -u j) (k+1)= -pref u (k+1):=by simp only [pref,sum_neg_distrib]
    simp only [runAbs,ih,P,abs_neg]

theorem shifted_splice_zones {n L:ℕ}(hn:Even n)(lp:0<L)(cut:4*L≤n)
    (u a b:ℕ→ℝ){μ κ δ D c:ℝ}(mp:0<μ)(kp:0<κ)(cp:0<c)(cb:2*c≤min (κ/4) μ)
    (D0:0≤D)
    (collar:exp (1/((2*L:ℕ):ℝ))≤1+δ)
    (tail:((2*L:ℕ):ℝ)*D*exp (-1/((2*L:ℕ):ℝ))^(n-2*L)≤κ/2)
    (word:∀r:Bool,∀x:ℝ,|x|≤1+δ→(kac (2*L) (firstWord a b r)).eval x≤ -(κ*evenMass L x))
    (bounded:∀r:Bool,∀j<2*L,|firstWord a b r j|≤D)
    (mid:∀r:Bool,∀x:ℝ,|x|≤exp (-1/((2*L:ℕ):ℝ))→
       |interiorRead n (2*L) (oldChart n u r) x|<κ*evenMass L x/2)
    (rawneg:∀r:Bool,∀x:ℝ,exp (-1/((2*L:ℕ):ℝ))≤x→x≤1→
       (kac (n+1) (oldChart n u r)).eval (-x)<0)
    (negcap:∀r:Bool,2*exp 1*runAbs (fun j=>(-1:ℝ)^j*oldChart n u r j) (2*L)+μ*exp 1≤κ*((L:ℝ)*exp (-1)))
    (rawpos:∀r:Bool,∀x:ℝ,exp (-1/((2*L:ℕ):ℝ))≤x→x≤1→
       0<(kac (n+1) (fun j=>c-oldChart n u r j)).eval x)
    (poscap:∀r:Bool,runAbs (oldChart n u r) (2*L)+2*runAbs (oldChart n u (!r)) (2*L)≤c*(((2*L:ℕ):ℝ)/3)):
    let v:=threePiece n (2*L) a b (fun j=>u j-μ)
    v n<0 ∧ ∀x:ℝ,(kac (n+1) v).eval x<0:=by
  let H:=2*L
  let e:=exp (-1/(H:ℝ))
  have H0:0<H:=by dsimp only [H];omega
  have Hn:2*H≤n:=by dsimp only [H];omega
  have ep:0<e:=exp_pos _
  have E:e≤1:=exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have one:1≤exp (1/(H:ℝ)):=one_le_exp_iff.mpr (by positivity)
  have he:Even H:=even_two_mul L
  let v:=threePiece n H a b (fun j=>u j-μ)
  apply negative_both_charts_global hn v
  intro r x xh
  have flip: firstWord b a r=firstWord a b (!r):=by cases r <;>rfl
  have shift:oldChart n (fun j=>u j-μ) r=(fun j=>oldChart n u r j-μ):=by cases r <;>rfl
  rw [show v=threePiece n H a b (fun j=>u j-μ) by rfl,chart_splice_eval Hn,shift]
  by_cases small:|x|≤e
  · have mass:1≤evenMass L x:=by cases L with | zero=>omega | succ _=>exact evenMass_first _ _
    have w:=word r x ((xh.trans one).trans collar)
    have m:=mid r x small
    have far:=reflected_end_bound Hn (firstWord b a r) small E D0 (by rw [flip];exact bounded _)
    apply shifted_negative_small_replacement hn he Hn (oldChart n u r) (firstWord a b r) (firstWord b a r) mp x (κ*evenMass L x) w m
    exact far.trans (tail.trans (by nlinarith only [mul_le_mul_of_nonneg_left mass kp.le]))
  · have lo:e≤|x|:=(le_of_not_ge small)
    have nz:x≠0:=by intro z;rw [z,abs_zero] at small;exact small ep.le
    have xr:=reciprocal_clock_bounds H0 lo xh
    by_cases xn:x<0
    · have eq:-(|x|)=x:=by rw [abs_of_neg xn,neg_neg]
      have ivn:x⁻¹<0:=inv_lt_zero.mpr xn
      have eqi:-(|x⁻¹|)=x⁻¹:=by rw [abs_of_neg ivn,neg_neg]
      have old:=raw_negative_shifted hn (oldChart n u r) (x:=x) mp (by rw [←eq];exact rawneg r |x| lo xh)
      have A:=shifted_negative_prefix_advance lp (oldChart n u r) (firstWord a b r) mp kp.le lo xr.2.2
        (by rw [eq];exact word r x (xr.2.2.trans collar)) (negcap r)
      rw [eq] at A
      have B:=shifted_negative_prefix_advance lp (oldChart n u (!r)) (firstWord a b (!r)) mp kp.le xr.1 xr.2.1
        (by rw [eqi];exact word (!r) x⁻¹ (xr.2.1.trans collar)) (negcap (!r))
      rw [eqi,←flip] at B
      have rev:(kac H (fun j=>oldChart n u (!r) j-μ)).eval x⁻¹=
          (kac H (fun j=>oldChart n u r (n-j)-μ)).eval x⁻¹:=by
        simp only [kac_eval]
        apply sum_congr rfl
        intro j hj
        have jn:j≤n:=by have :=mem_range.mp hj;omega
        cases r <;>simp [oldChart,Nat.sub_sub_self jn]
      rw [rev] at B
      exact (negative_large_replacement hn Hn (fun j=>oldChart n u r j-μ) _ _ nz A B).trans_lt old
    · have xn':0≤x:=le_of_not_gt xn
      have lx:e≤x:=by simpa only [abs_of_nonneg xn'] using lo
      have hx:x≤1:=by simpa only [abs_of_nonneg xn'] using xh
      let f:=fun j=> -firstWord a b r j
      let g:=fun j=> -firstWord b a r j
      let z:=fun j=> -oldChart n u r j
      have w₁:κ*evenMass L x≤(kac H f).eval x:=by
        rw [kac_neg_stream]
        linarith only [word r x ((xh.trans one).trans collar)]
      have w₂:0≤(kac H g).eval x⁻¹:=by
        rw [kac_neg_stream,flip]
        have W:=word (!r) x⁻¹ (xr.2.1.trans collar)
        linarith only [W,mul_nonneg kp.le (evenMass_nonneg L x⁻¹)]
      have cap':runAbs z H+2*runAbs (fun j=>z (n-j)) H≤c*((H:ℝ)/3):=by
        dsimp only [z]
        rw [runAbs_neg_stream]
        have q:runAbs (fun j=> -oldChart n u r (n-j)) H=runAbs (oldChart n u (!r)) H:=by
          rw [runAbs_neg_stream]
          apply runAbs_data
          intro j hj
          have jn:j≤n:=by omega
          cases r <;>simp [oldChart,Nat.sub_sub_self jn]
        rw [q];exact poscap r
      have P:=spliced_whole_positive_drift cut lp f g z mp kp cp cb lx hx w₁ w₂
        (by simpa only [z,sub_eq_add_neg] using rawpos r x lx hx) cap'
      have q:(fun j=> -threePiece n H (firstWord a b r) (firstWord b a r) (fun j=>oldChart n u r j-μ) j)=
          threePiece n H f g (fun j=>μ+z j):=by
        funext j
        simp only [threePiece,f,g,z]
        split_ifs <;>ring
      rw [←q,kac_neg_stream] at P
      exact neg_pos.mp P

#print axioms shifted_splice_zones
end KiwiLean.R033
