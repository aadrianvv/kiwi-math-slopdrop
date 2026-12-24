import KiwiLean.R404.Dec23FinitePhysicalTail
/-! Positive exact-size mass in **every** bounded-ratio block of sizes.
This follows from actual two-sided cumulative estimates, not convergence.
It prevents arbitrarily long multiplicative gaps in the support of the
normalized mass. -/
noncomputable section
open Set MeasureTheory Filter Real Finset
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular

private theorem finiteVolumeTail_split_interval_local (p:Icc (0:ℝ) 1) (n r:ℕ) :
    (∑ i∈Finset.range r, fullVolumeMass p (n+i))+finiteClusterVolumeTail p (n+r)=finiteClusterVolumeTail p n := by
  have H:=hasSum_finiteClusterVolumeTail p n
  have T:=hasSum_finiteClusterVolumeTail p (n+r)
  have he:(∑'i:ℕ,fullVolumeMass p (n+(i+r)))=finiteClusterVolumeTail p (n+r):=by
    simpa only [Nat.add_assoc,Nat.add_comm r] using T.tsum_eq
  have eq:=H.summable.sum_add_tsum_nat_add r
  change _+(∑'i:ℕ,fullVolumeMass p (n+(i+r)))=_ at eq
  rwa [he,H.tsum_eq] at eq

theorem finite_size_positive_in_every_late_block (p:Icc (0:ℝ) 1) {ζ a B:ℝ} (zpos:0<ζ) (apos:0<a)
    (tail:∀ᶠ n:ℕ in atTop, a*(n:ℝ)^(-ζ)≤finiteClusterVolumeTail p n ∧
      finiteClusterVolumeTail p n≤B*(n:ℝ)^(-ζ)) :
    ∃ M:ℕ,2≤M ∧ ∃δ:ℝ,0<δ ∧ ∀ᶠ n:ℕ in atTop,
      ∃j:ℕ,n≤j ∧ j<M*n ∧ δ≤(n:ℝ)^(1+ζ)*fullVolumeMass p j := by
  have lim:Tendsto (fun m:ℕ=>B*(m:ℝ)^(-ζ)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_apply] using ((tendsto_rpow_neg_atTop zpos).comp tendsto_natCast_atTop_atTop).const_mul B
  obtain ⟨M,M2,mulBelow⟩:=((eventually_ge_atTop (2:ℕ)).and (lim.eventually (eventually_lt_nhds (half_pos apos)))).exists
  have Mp:0<(M:ℝ):=Nat.cast_pos.mpr (by omega)
  let δ:=a/(4*(M:ℝ))
  have δp:0<δ:=by dsimp only [δ];positivity
  refine ⟨M,M2,δ,δp,?_⟩
  obtain ⟨N,tail'⟩:=eventually_atTop.mp tail
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop N] with n hn Nn
  have np:0<(n:ℝ):=Nat.cast_pos.mpr hn
  let r:=M*n-n
  have Mn:n≤M*n:=by simpa only [one_mul] using Nat.mul_le_mul_right n (show 1≤M by omega)
  have eq:n+r=M*n:=by dsimp [r];omega
  have q:0<(n:ℝ)^(-ζ):=Real.rpow_pos_of_pos np _
  have gap:finiteClusterVolumeTail p (n+r) ≤ (a/2)*(n:ℝ)^(-ζ):=by
    have H:=(tail' (M*n) (Nn.trans Mn)).2
    rw [eq]
    refine H.trans ?_
    rw [Nat.cast_mul,Real.mul_rpow Mp.le np.le,←mul_assoc]
    exact mul_le_mul_of_nonneg_right mulBelow.le q.le
  let mass0:=δ*(n:ℝ)^(-(1+ζ))
  have massp:0<mass0:=mul_pos δp (Real.rpow_pos_of_pos np _)
  have am:(M:ℝ)*(n:ℝ)*mass0=(a/4)*(n:ℝ)^(-ζ):=by
    have he:(n:ℝ)*(n:ℝ)^(-(1+ζ))=(n:ℝ)^(-ζ):=by
      conv_lhs=>lhs;rw [←Real.rpow_one (n:ℝ)]
      rw [←Real.rpow_add np];congr 1;ring
    dsimp only [mass0,δ]
    calc
      _ = ((M:ℝ)*(a/(4*(M:ℝ))))*((n:ℝ)*(n:ℝ)^(-(1+ζ))):=by ring
      _ = _ := by rw [he];field_simp
  have posi:∃i∈Finset.range r,mass0≤fullVolumeMass p (n+i):=by
    by_contra! h
    have S: (∑i∈Finset.range r,fullVolumeMass p (n+i))≤(a/4)*(n:ℝ)^(-ζ):=calc
      _ ≤ ∑_i∈Finset.range r,mass0:=Finset.sum_le_sum (fun i hi=>(h i hi).le)
      _ = (r:ℝ)*mass0:=by simp
      _ ≤ ((M:ℝ)*(n:ℝ))*mass0:=by
          apply mul_le_mul_of_nonneg_right _ massp.le
          exact_mod_cast (show r≤M*n by dsimp [r];omega)
      _ = _:=am
    have base:=(tail' n Nn).1
    have s:=finiteVolumeTail_split_interval_local p n r
    have hpos:=mul_pos apos q
    linarith only [base,S,gap,s,hpos]
  obtain ⟨i,hi,good⟩:=posi
  have ir:=Finset.mem_range.mp hi
  refine ⟨n+i,Nat.le_add_right _ _,by omega,?_⟩
  have gt:=mul_le_mul_of_nonneg_left good (Real.rpow_nonneg np.le (1+ζ))
  change (n:ℝ)^(1+ζ)*(δ*(n:ℝ)^(-(1+ζ)))≤_ at gt
  rwa [mul_left_comm _ δ,←Real.rpow_add np,add_neg_cancel,Real.rpow_zero,mul_one] at gt

#print axioms finite_size_positive_in_every_late_block
end KiwiLean.R404.Triangular
