import KiwiLean.R033.PhysicalInterpolation
/-! The sign arrays from the coupling control the genuine Laplace
transform on every log-time, including every complete or partially
retained dyadic block of the original finite polynomial. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem exists_two_cell (n:ℕ)(hn:0<n)(x:ℝ)(hx:0≤x)(he:x≤2*(n:ℝ)):
    ∃k:ℕ,k<n ∧ ∃r:ℝ,0≤r ∧ r≤2 ∧ x=2*(k:ℝ)+r:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases h:0<n ∧ x≤2*(n:ℝ)
    · obtain ⟨k,kn,r,a,b,e⟩:=ih h.1 h.2
      exact ⟨k,Nat.lt_succ_of_lt kn,r,a,b,e⟩
    · have low:2*(n:ℝ)≤x:=by
        by_cases nz:n=0
        · simpa only [nz,Nat.cast_zero,mul_zero] using hx
        · exact le_of_not_ge (fun o=>h ⟨Nat.pos_of_ne_zero nz,o⟩)
      rw [Nat.cast_succ] at he
      exact ⟨n,Nat.lt_succ_self _,x-2*(n:ℝ),sub_nonneg.mpr low,by linarith only [he],by ring⟩

theorem paritySteps_truncate {n m:ℕ}(mn:m≤n)(q d:ℝ)(d0:0≤d)(u:ℕ→ℝ)(y:ℝ)(stop:y≤q+2*(m:ℝ)):
    paritySteps n q d u y=paritySteps m q d u y:=by
  unfold paritySteps
  let f:=fun j:ℕ=>atomStep (q+2*(j:ℝ)+d) (u j) y
  change (∑j∈range n,f j)=(∑j∈range m,f j)
  rw [←sum_range_add_sum_Ico f mn]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro j hj
  have K:(m:ℝ)≤j:=by exact_mod_cast (Finset.mem_Ico.mp hj).1
  have e:¬(q+2*(j:ℝ)+d<y):=by linarith only [stop,K,d0]
  simp only [f,atomStep,ite_eq_right e]

def signPosition (n:ℕ)(q:ℝ):Fin n⊕Fin n→ℝ:=Sum.elim (fun j=>q+2*(j.val:ℝ)) (fun j=>q+2*(j.val:ℝ)+1)
def signLetter (n:ℕ)(u v:ℕ→ℝ)(s:ℝ):Fin n⊕Fin n→ℝ:=Sum.elim (fun j=>u j.val) (fun j=>s*v j.val)

theorem signed_cumulative (n:ℕ)(q s y:ℝ)(u v:ℕ→ℝ):
    (∑j:Fin n⊕Fin n,atomStep (signPosition n q j) (signLetter n u v s j) y)=
      paritySteps n q 0 u y+s*paritySteps n q 1 v y:=by
  have linear (c a:ℝ):atomStep c (s*a) y=s*atomStep c a y:=by
    unfold atomStep;split <;>simp
  rw [Fintype.sum_sum_type]
  simp only [signPosition,signLetter,Sum.elim_inl,Sum.elim_inr,linear,←Finset.mul_sum]
  unfold paritySteps
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>atomStep (q+2*(j:ℝ)) (u j) y) n,
    Fin.sum_univ_eq_sum_range (fun j:ℕ=>atomStep (q+2*(j:ℝ)+1) (v j) y) n]
  simp only [add_zero]

theorem coupled_block_transform (F:FBM (1/2))(wPos wNeg:F.Ω)
    (u v g f:ℕ→ℝ) {n m:ℕ}(mp:0<m)(mn:m≤n)(q:ℝ)
    (zPos:F.B 0 wPos=0)(zNeg:F.B 0 wNeg=0)
    (pos:∀j,j<n→F.B (2*((j:ℝ)+1)) wPos-F.B (2*(j:ℝ)) wPos=g j+f j)
    (neg:∀j,j<n→F.B (2*((j:ℝ)+1)) wNeg-F.B (2*(j:ℝ)) wNeg=g j-f j)
    (b:Bool)(t:ℝ):
    let s:ℝ:=if b then -1 else 1
    let w:=if b then wNeg else wPos
    |(∑j:Fin m⊕Fin m,pulse t (signPosition m q j)*signLetter m u v s j)-
       brownianPulse F (a:=q) (b:=q+2*(m:ℝ)) (le_add_of_nonneg_right (by positivity)) t w|≤
      pulse t q*(runAbs (fun j=>u j-g j) n+runAbs (fun j=>v j-f j) n+
        4*(cellRadius F (2*n) wPos+cellRadius F (2*n) wNeg)):=by
  dsimp only
  have mp':0<(m:ℝ):=by exact_mod_cast mp
  have inside(j:Fin m⊕Fin m):q≤signPosition m q j:=by
    cases j with
    | inl j=>change q≤q+2*(j.val:ℝ);linarith only [Nat.cast_nonneg (α:=ℝ) j.val]
    | inr j=>change q≤q+2*(j.val:ℝ)+1;linarith only [Nat.cast_nonneg (α:=ℝ) j.val]
  have extent(j:Fin m⊕Fin m):signPosition m q j<q+2*(m:ℝ):=by
    cases j with
    | inl j=>
      have J:(j.val:ℝ)<m:=by exact_mod_cast j.isLt
      change q+2*(j.val:ℝ)<q+2*(m:ℝ)
      linarith only [J]
    | inr j=>
      have J:(j.val:ℝ)+1≤m:=by exact_mod_cast j.isLt
      change q+2*(j.val:ℝ)+1<q+2*(m:ℝ)
      linarith only [J]
  apply discrete_brownian_pulse_gap F (show q<q+2*(m:ℝ) by linarith only [mp']) _ _ inside extent _
  intro y hy
  rw [signed_cumulative,←paritySteps_truncate mn q 0 le_rfl _ y hy.2,
    ←paritySteps_truncate mn q 1 zero_le_one _ y hy.2]
  have hmn:(m:ℝ)≤n:=by exact_mod_cast mn
  obtain ⟨k,kn,r,r0,r2,e⟩:=exists_two_cell n (lt_of_lt_of_le mp mn) (y-q) (sub_nonneg.mpr hy.1) (by linarith only [hmn,hy.2])
  have e':y=q+2*(k:ℝ)+r:=by linarith only [e]
  rw [e,e']
  exact actual_cell_primitive_error F wPos wNeg u v g f kn q r0 r2 zPos zNeg pos neg b
#print axioms coupled_block_transform
end KiwiLean.R033
