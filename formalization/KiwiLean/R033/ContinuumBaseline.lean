import KiwiLean.R033.ContinuousMeshProfile
/-! Width-uniform summable polynomial wall for the continuum finite
Gaussian interval. Ordinary marks are priced on both their own and
opposite orderings, and the unpaired middle group is included. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem mesh_price_to_physical {α J D p C:ℝ}(a0:0≤α)(j0:0<J)(d0:0<D)(p0:0≤p)(c0:0≤C)
    (b:D≤(1+α)*J):C/J^p≤((1+α)^p*C)/D^p:=by
  have P:=Real.rpow_le_rpow d0.le b p0
  rw [Real.mul_rpow (by linarith:0≤1+α) j0.le] at P
  rw [div_le_div_iff₀ (rpow_pos_of_pos j0 p) (rpow_pos_of_pos d0 p)]
  exact (mul_le_mul_of_nonneg_left P c0).trans_eq (by ring)

theorem baseline_level_positive {p η:ℝ}(e0:0<η)(n i:ℕ):0<baselineLevel p η n i:=by unfold baselineLevel;positivity
theorem baseline_sum_ge_one {p η:ℝ}(e0:0<η){n:ℕ}(hn:0<n):1≤∑i∈range n,baselineLevel p η n i:=by
  have H:=Finset.single_le_sum (f:=baselineLevel p η n) (fun i _=>(baseline_level_positive e0 n i).le) (Finset.mem_range.mpr hn)
  have J:1≤baselineLevel p η n 0:=by
    simp only [baselineLevel,Nat.cast_zero,zero_add,Real.one_rpow,div_one];exact le_add_of_nonneg_right (pow_nonneg e0.le _)
  exact J.trans H

theorem continuum_physical_baseline {p α η:ℝ}(hp:1<p)(a0:0<α)(e0:0<η)(e1:η<1):
    ∃C:ℝ,0≤C ∧ ∀{s c t:ℝ}{n:ℕ},0<n→s+((n-1:ℕ):ℝ)*α≤c→c≤s+(n:ℝ)*α→s≤t→t≤c→
    (∑i∈range n,baselineLevel p η n i*blockProfile (s+(i:ℝ)*α) t)+
    (1+∑i∈range n,baselineLevel p η n i)*blockProfile c t
      ≤C/(1+min (t-s) (c-t))^p:=by
  let ρ:=exp (-α/2)
  let K:=exp (α/2)
  have r0:0<ρ:=exp_pos _
  have r1:ρ<1:=exp_lt_one_iff.mpr (by linarith)
  have k0:0≤K:=(exp_pos _).le
  obtain ⟨A,a,S⟩:=dyadic_baseline_convolution (by linarith:0≤p) r0 r1 e0 e1
  obtain ⟨B,b,T⟩:=dyadic_baseline_opposite hp r0 r1 e0 e1
  let M:=K*(A+2*B)
  have m0:0≤M:=mul_nonneg k0 (by linarith)
  refine ⟨(1+α)^p*M,mul_nonneg (rpow_nonneg (by linarith) _) m0,?_⟩
  intro s c t n hn last final st tc
  obtain ⟨j,hj,hlo,hhi⟩:=mesh_bin a0 hn st (tc.trans final)
  obtain ⟨own,opp,gap⟩:=mesh_profile_prices a0 hj last final tc hlo hhi
  let v:=baselineLevel p η n
  let J:=((min j (n-1-j):ℕ):ℝ)+1
  let D:=1+min (t-s) (c-t)
  have vp(i):0≤v i:=(baseline_level_positive e0 n i).le
  have E:(∑i∈range n,v i*blockProfile (s+(i:ℝ)*α) t)≤K*(A/J^p):=by
    calc _ ≤ ∑i∈range n,K*(ρ^shellGap i j*v i):=by
              apply Finset.sum_le_sum;intro i _
              exact (mul_le_mul_of_nonneg_left (own i) (vp i)).trans_eq (by ring)
         _ = K*(∑i∈range n,ρ^shellGap i j*v i):=by rw [Finset.mul_sum]
         _ ≤ K*(A/J^p):=mul_le_mul_of_nonneg_left (S n j hj) k0
  have U:0≤∑i∈range n,v i:=Finset.sum_nonneg (fun i _=>vp i)
  have G:1≤∑i∈range n,v i:=baseline_sum_ge_one e0 hn
  have F:(1+∑i∈range n,v i)*blockProfile c t≤2*K*(B/J^p):=by
    calc _ ≤ (2*∑i∈range n,v i)*(K*ρ^(n-1-j)):=mul_le_mul (by linarith) opp
               (by unfold blockProfile;split <;>exact (exp_pos _).le) (by linarith)
         _ = (2*K)*(ρ^(n-1-j)*∑i∈range n,v i):=by ring
         _ ≤ _:=mul_le_mul_of_nonneg_left (T n j) (by linarith)
  have j0:0<J:=by dsimp only [J];positivity
  have d0:0<D:=by dsimp only [D];have:=le_min (sub_nonneg.mpr st) (sub_nonneg.mpr tc);linarith
  exact ((add_le_add E F).trans_eq (by dsimp only [M];ring)).trans
    (mesh_price_to_physical a0.le j0 d0 (by linarith) m0 gap)
#print axioms continuum_physical_baseline
end KiwiLean.R033
