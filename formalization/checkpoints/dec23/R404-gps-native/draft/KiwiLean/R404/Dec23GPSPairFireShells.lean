import KiwiLean.R404.Dec23GPSPairFirePrice
import KiwiLean.R404.Dec23GPSDyadicCount
import KiwiLean.R404.Dec23GPSHalfPowerScales

/-! Unmarked two-point price, including the near-diagonal sites for which
two microscopic balls overlap. Counting the actual lattice shell charges
2^(n/2), rather than losing all decay in the marked separation radius. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks GPSScale

def pairFee (p q:Bias) (j n:ℕ):ℝ:=if 3≤n then (q:ℝ)^2*(frozenCost p 0 (2^(n-3)))^2*frozenCost p (2^(n+2)) (2^j)
  else (q:ℝ)^2*frozenCost p 0 (2^j)
theorem pairFee_nonneg (p q:Bias) (j n:ℕ):0≤pairFee p q j n:=by
  unfold pairFee;split_ifs <;> exact mul_nonneg (by positivity) measureReal_nonneg

theorem dyadic_pair_bill (p q:Bias) {i z:Site} {n j:ℕ} (lo:2^n≤latticeDist i z) (hi:latticeDist i z≤2*2^n)
    (room:n+2<j):((siteLaw p).prod (siteLaw q)).real (pairFired i z (2^j))≤pairFee p q j n:=by
  have ne:i≠z:=by rintro rfl;rw [latticeDist_self] at lo;have:=Nat.one_le_pow n 2 (by decide);omega
  unfold pairFee;split_ifs with h
  · have eq:(2:ℕ)^n=8*2^(n-3):=by
      calc _ = 2^((n-3)+3):=congrArg (fun k:ℕ=>(2:ℕ)^k) (by omega)
           _ = _ := by rw [pow_add];omega
    have d:4*2^n=2^(n+2):=by rw [pow_add];omega
    rw [←d];apply pair_fire_cost p q ne (Nat.one_le_pow _ _ (by decide)) _ lo hi
    · have:=Nat.one_le_pow (n-3) 2 (by decide);omega
    · rw [d];exact Nat.pow_lt_pow_right (by decide) room
  · exact pair_fire_near p q ne _

def neighborAlarm (S:Finset Site) (k t:ℕ):PairEvent:={w|∃x∈S,∃z:Site,z≠x ∧ latticeDist x z≤k ∧ w∈pairFired x z t}

theorem close_count (S:Finset Site) (p q:Bias) (k K j:ℕ) (bound:k<2^(K+1)) (room:K+2<j):
    ((siteLaw p).prod (siteLaw q)).real (neighborAlarm S k (2^j))≤(S.card:ℝ)*(∑n∈range (K+1),25*4^n*pairFee p q j n):=by
  let μ:=(siteLaw p).prod (siteLaw q)
  let W:=middleSites 0 k
  let E:=fun (x:S) (z:W)=>pairFired x.val (x.val+z.val) (2^j)
  have incl:neighborAlarm S k (2^j)⊆⋃x:S,⋃z:W,E x z:=by
    rintro w ⟨x,hx,z,nz,dist,pair⟩
    have eq:latticeDist 0 (z-x)=latticeDist x z:=by
      simpa only [add_zero,add_sub_cancel] using (latticeDist_add_left x 0 (z-x)).symm
    have bd:z-x∈band 0 0 k:=by
      change latticeDist 0 (z-x)≤k ∧ ¬ latticeDist 0 (z-x)≤0
      rw [eq];refine ⟨dist,?_⟩;intro zero
      apply nz
      change siteRadius (z-x)≤0 at zero
      obtain ⟨i,j⟩:=x;obtain ⟨a,b⟩:=z
      simpa [siteRadius,Prod.ext_iff,sub_eq_zero] using zero
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_iUnion.mpr ⟨⟨z-x,(finite_band _ _ _).mem_toFinset.mpr bd⟩,by simpa [E] using pair⟩⟩
  have point (x:S) (z:W):μ.real (E x z)≤pairFee p q j (idx z):=by
    have loc:=idx_control z
    have eq:latticeDist x.val (x.val+z.val)=latticeDist 0 z.val:=by simpa only [add_zero] using latticeDist_add_left x.val 0 z.val
    have H:idx z<K+1:=Nat.log_lt_of_lt_pow (by have a:=loc.1;have:=Nat.one_le_pow (idx z) 2 (by decide);omega)
      ((show latticeDist 0 z≤k from ((finite_band 0 0 k).mem_toFinset.mp z.prop).1).trans_lt bound)
    exact dyadic_pair_bill p q (eq.symm ▸ loc.1) (eq.symm ▸ loc.2) (by omega)
  have cost(x:S):μ.real (⋃z:W,E x z)≤∑n∈range (K+1),25*4^n*pairFee p q j n:=
    ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun z _=>point x z))).trans
      (dyadic_sum 0 k (K+1) bound _ (pairFee_nonneg p q j))
  refine ((measureReal_mono (μ:=μ) incl).trans (measureReal_iUnion_fintype_le _)).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun x _=>cost x)

#print axioms dyadic_pair_bill
#print axioms close_count
end KiwiLean.R404.Triangular.GPSLocal
