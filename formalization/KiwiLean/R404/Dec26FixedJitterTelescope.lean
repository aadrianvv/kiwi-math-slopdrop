import KiwiLean.R404.Dec26CommonPositiveMultiple
/-! Average mesh rounding can be paid by forward price increments without
assuming any of those prices themselves converge. This is a fixed-window
telescoping bound, with no renormalization or probabilistic inputs. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory Filter
open scoped Classical Topology BigOperators
noncomputable section

theorem finite_shift_budget (g:ℕ→ℝ)(bound:∀i,g i∈Icc 0 1)(T N:ℕ):
    ∑i∈Finset.range N,(g (i+T)-g i)≤(T:ℝ):=by
  have split:=Finset.sum_range_add g T N
  have other:=Finset.sum_range_add g N T
  have eq:(∑i∈Finset.range T,g i)+(∑i∈Finset.range N,g (i+T))=
      (∑i∈Finset.range N,g i)+(∑i∈Finset.range T,g (N+i)):=by
    simpa only [Nat.add_comm T N,add_comm T] using split.symm.trans (by simpa only [Nat.add_comm T N] using other)
  have low:0≤∑i∈Finset.range T,g i:=Finset.sum_nonneg fun i _=>(bound i).1
  have high:(∑i∈Finset.range T,g (N+i))≤(T:ℝ):=by
    calc _≤∑_i∈Finset.range T,(1:ℝ):=Finset.sum_le_sum (fun i _=>(bound (N+i)).2)
         _=T:=by simp
  rw [Finset.sum_sub_distrib]
  linarith

theorem little_mean_of_forward_prices (f g:ℕ→ℝ)(bounded:∀i,f i∈Icc 0 1)(bounds:∀i,g i∈Icc 0 1)
    (pay:∀δ:ℝ,0<δ→∃T:ℕ,∃C:ℝ,0≤C ∧ ∀ᶠi:ℕ in atTop,f i≤C*(g (i+T)-g i)+δ):
    Tendsto (fun N:ℕ=>(∑i∈Finset.range N,f i)/(N:ℝ)) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have hp:0<ε/2:=by linarith
  obtain ⟨T,C,cp,h⟩:=pay _ hp
  obtain ⟨M,ok⟩:=eventually_atTop.mp h
  obtain ⟨L,lt⟩:=exists_nat_gt (((M:ℝ)+C*T)/(ε/2))
  filter_upwards [eventually_ge_atTop (max M (L+1))] with N high
  have mN:M≤N:=(le_max_left ..).trans high
  have big:L<N:=lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right ..).trans high)
  have np:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have small:(M:ℝ)+C*T<(N:ℝ)*(ε/2):=by
    apply (div_lt_iff₀ hp).mp
    exact lt.trans (by exact_mod_cast big)
  let q:=N-M
  have mq:M+q=N:=by dsimp only [q];omega
  have initial:(∑i∈Finset.range M,f i)≤(M:ℝ):=by
    calc _≤∑_i∈Finset.range M,(1:ℝ):=Finset.sum_le_sum (fun i _=>(bounded i).2)
         _=M:=by simp
  have tail:(∑i∈Finset.range q,f (M+i))≤C*T+(q:ℝ)*(ε/2):=by
    have budget:=finite_shift_budget (fun i=>g (M+i)) (fun i=>bounds _) T q
    simp only [←Nat.add_assoc] at budget
    calc _≤∑i∈Finset.range q,(C*(g (M+i+T)-g (M+i))+ε/2):=
          Finset.sum_le_sum (fun i _=>ok _ (by omega))
         _=C*(∑i∈Finset.range q,(g (M+i+T)-g (M+i)))+(q:ℝ)*(ε/2):=by
           simp only [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
         _≤_:=add_le_add (mul_le_mul_of_nonneg_left budget cp) le_rfl
  have smallQ:(q:ℝ)*(ε/2)≤(N:ℝ)*(ε/2):=mul_le_mul_of_nonneg_right (by exact_mod_cast (show q≤N by omega)) hp.le
  have low:0≤∑i∈Finset.range N,f i:=Finset.sum_nonneg fun i _=>(bounded i).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg low np.le),(div_lt_iff₀ np)]
  rw [←mq,Finset.sum_range_add]
  push_cast
  have eq:(M:ℝ)+(q:ℝ)=(N:ℝ):=by exact_mod_cast mq
  rw [eq]
  linarith only [initial,tail,small,smallQ]

#print axioms finite_shift_budget
#print axioms little_mean_of_forward_prices
end
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
