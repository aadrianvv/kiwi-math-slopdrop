import KiwiLean.R033.ProfileEndBounds
import KiwiLean.R033.PrimitiveProfile
/-! Passage from the dyadic block budget to the original continuum of
logarithmic times. The final block may end anywhere between two successive
dyadic sites. Both the own- and opposite-order profiles are accounted for. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem mesh_bin {s α t:ℝ}(_a0:0<α){n:ℕ}(hn:0<n)(lo:s≤t)(hi:t≤s+(n:ℝ)*α):
    ∃j<n,s+(j:ℝ)*α≤t ∧ t≤s+((j:ℝ)+1)*α:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases cap:t<s+(n:ℝ)*α
    · have h:0<n:=by
        by_contra! h
        have en:n=0:=by omega
        subst n;simp only [Nat.cast_zero,zero_mul,add_zero] at cap;exact (not_lt_of_ge lo) cap
      obtain ⟨j,hj,hlo,hhi⟩:=ih h cap.le
      exact ⟨j,Nat.lt_trans hj (Nat.lt_succ_self _),hlo,hhi⟩
    · exact ⟨n,Nat.lt_succ_self _,le_of_not_gt cap,by simpa only [Nat.cast_succ] using hi⟩

theorem mesh_abs_gap (α s:ℝ)(a0:0≤α)(i j:ℕ):|(s+(i:ℝ)*α)-(s+(j:ℝ)*α)|=(shellGap i j:ℝ)*α:=by
  by_cases ij:i≤j
  · have C:(i:ℝ)≤(j:ℝ):=by exact_mod_cast ij
    have H:=mul_le_mul_of_nonneg_right C a0
    rw [abs_of_nonpos (by linarith only [H]),shellGap,Nat.sub_eq_zero_of_le ij,Nat.zero_add,Nat.cast_sub ij]
    ring
  · have ji:j ≤ i:=le_of_not_ge ij
    have C:(j:ℝ)≤(i:ℝ):=by exact_mod_cast ji
    have H:=mul_le_mul_of_nonneg_right C a0
    rw [abs_of_nonneg (by linarith only [H]),shellGap,Nat.sub_eq_zero_of_le ji,Nat.add_zero,Nat.cast_sub ji]
    ring

theorem profile_abs_major (s t:ℝ):blockProfile s t≤exp (-|t-s|/2):=by
  unfold blockProfile
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    exact exp_le_exp.mpr (by linarith only [le_of_not_ge h])

theorem mesh_profile_prices {α s c t:ℝ}(a0:0<α){n j:ℕ}(hj:j<n)
    (last:s+((n-1:ℕ):ℝ)*α≤c)(final:c≤s+(n:ℝ)*α)(cut:t≤c)
    (jl:s+(j:ℝ)*α≤t)(jr:t≤s+((j:ℝ)+1)*α):
    (∀i:ℕ,blockProfile (s+(i:ℝ)*α) t≤exp (α/2)*(exp (-α/2))^shellGap i j) ∧
    blockProfile c t≤exp (α/2)*(exp (-α/2))^(n-1-j) ∧
    1+min (t-s) (c-t)≤(1+α)*(((min j (n-1-j):ℕ):ℝ)+1):=by
  have b0:j≤n-1:=by omega
  have ne:n-1+1=n:=by omega
  have nn:((n-1:ℕ):ℝ)+1=(n:ℝ):=by exact_mod_cast ne
  have hh:((n-1-j:ℕ):ℝ)=((n-1:ℕ):ℝ)-(j:ℝ):=Nat.cast_sub b0
  have edge:|t-(s+(j:ℝ)*α)|≤α:=by rw [abs_of_nonneg (sub_nonneg.mpr jl)];linarith only [jr]
  refine ⟨?_,?_,?_⟩
  · intro i
    have tri:=abs_sub_le (s+(i:ℝ)*α) t (s+(j:ℝ)*α)
    rw [mesh_abs_gap α s a0.le i j,abs_sub_comm (s+(i:ℝ)*α) t] at tri
    apply (profile_abs_major ..).trans
    rw [←Real.exp_nat_mul,←Real.exp_add]
    exact exp_le_exp.mpr (by linarith only [tri,edge])
  · apply (profile_abs_major ..).trans
    rw [←Real.exp_nat_mul,←Real.exp_add,hh,abs_of_nonpos (sub_nonpos.mpr cut)]
    apply exp_le_exp.mpr
    linarith only [last,jr]
  · have L:=min_le_left (t-s) (c-t)
    have R:=min_le_right (t-s) (c-t)
    by_cases le:j≤n-1-j
    · rw [min_eq_left le]
      nlinarith only [L,jr,Nat.cast_nonneg (α:=ℝ) j]
    · rw [min_eq_right (le_of_not_ge le),hh]
      have h:(j:ℝ)≤((n-1:ℕ):ℝ):=by exact_mod_cast b0
      rw [←nn] at final
      nlinarith only [R,final,jl,h]

#print axioms mesh_profile_prices
end KiwiLean.R033