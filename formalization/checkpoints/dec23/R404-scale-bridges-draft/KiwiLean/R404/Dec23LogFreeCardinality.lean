import KiwiLean.R404.Dec23LogFreeFisher
import KiwiLean.R404.Dec23TailAtomicVariation
/-! Full, signed pointwise comparison on the square-root atom scale of
the true triangular site law. In particular any known critical sharp
amplitude transfers unchanged throughout this moving subwindow. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Filter Finset Set Function Real MeasureTheory KiwiLean.R398.Arm RecordCross
open scoped ENNReal Topology Classical BigOperators

theorem square_from_tail {q:ℕ→ℝ}{d D:ℝ}(raw:HasSum q d)(non:∀k,0≤q k)
    (bounds:∀k,|q (k+1)-q k|≤D):q 0^2≤2*D*d:=by
  have one(k:ℕ):q k^2≤2*D*q k+q (k+1)^2:=by
    have up:q k-q (k+1)≤D:=(le_abs_self _).trans ((abs_sub_comm (q k) (q (k+1))) ▸ bounds k)
    nlinarith only [sq_nonneg (q (k+1)-q k),mul_nonneg (non k) (sub_nonneg.mpr up)]
  have sum(s:ℕ):q 0^2≤2*D*(∑i∈range s,q i)+q s^2:=by
    induction s with
    | zero=>simp
    | succ s ih=>rw [sum_range_succ];nlinarith only [ih,one s]
  have vanished:Tendsto (fun s:ℕ=>(q s)^2) atTop (𝓝 0):=by
    simpa only [zero_pow (by decide:(2:ℕ)≠0)] using raw.summable.tendsto_atTop_zero.pow 2
  have H:Tendsto (fun s:ℕ=>2*D*(∑i∈range s,q i)+q s^2) atTop (𝓝 (2*D*d)):=by
    simpa only [add_zero] using (raw.tendsto_sum_nat.const_mul (2*D)).add vanished
  exact le_of_tendsto_of_tendsto tendsto_const_nhds H (Eventually.of_forall sum)

theorem log_free_critical_atom_difference {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (p:ℕ→Icc (0:ℝ) 1)(small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*(fullVolumeMass (p n) n-fullVolumeMass critical n)) atTop (𝓝 0):=by
  let α:ℝ:=96/91
  obtain ⟨B,bp,H⟩:=log_free_cardinal_derivatives cp lim p small 1
  have zero:Tendsto (fun n:ℕ=>|2*(critical:ℝ)-1| *sqrt n) atTop (𝓝 0):=by
    norm_num [critical]
  obtain ⟨C,cc,V⟩:=log_free_cardinal_derivatives cp lim (fun _=>critical) zero 1
  let K:=B+C
  have vanish:=log_free_scaled_tail_l1 cp lim p small
  have dom:Tendsto (fun n:ℕ=>2*K*((n:ℝ)^(5/91:ℝ)*tailL1 (p n) n)) atTop (𝓝 0):=by
    simpa only [mul_zero] using vanish.const_mul (2*K)
  have bounded:∀ᶠ n:ℕ in atTop,((n:ℝ)^α*(fullVolumeMass (p n) n-fullVolumeMass critical n))^2≤
      2*K*((n:ℝ)^(5/91:ℝ)*tailL1 (p n) n):=by
    filter_upwards [H,V,eventually_gt_atTop (0:ℕ)] with n P Q natPos
    have np:0<(n:ℝ):=Nat.cast_pos.mpr natPos
    let s:=(n:ℝ)^(α+1)
    have sp:0<s:=Real.rpow_pos_of_pos np _
    let a:=fullVolumeMass (p n)
    let b:=fullVolumeMass critical
    let q(k:ℕ):ℝ:=|a (n+k)-b (n+k)|
    have step(k:ℕ):|q (k+1)-q k|≤K/s:=by
      have A:|a ((n+k)+1)-a (n+k)|≤B/s:=(le_div_iff₀ sp).mpr (by
        simpa only [s,α,a,mul_comm,Nat.cast_one,diff] using P (n+k) (Nat.le_add_right n k))
      have E:|b ((n+k)+1)-b (n+k)|≤C/s:=(le_div_iff₀ sp).mpr (by
        simpa only [s,α,b,mul_comm,Nat.cast_one,diff] using Q (n+k) (Nat.le_add_right n k))
      calc _ ≤ |(a ((n+k)+1)-b ((n+k)+1))-(a (n+k)-b (n+k))|:=abs_abs_sub_abs_le_abs_sub _ _
           _=|(a ((n+k)+1)-a (n+k))-(b ((n+k)+1)-b (n+k))|:=by congr 1;ring
           _≤|a ((n+k)+1)-a (n+k)|+|b ((n+k)+1)-b (n+k)|:=abs_sub _ _
           _≤B/s+C/s:=add_le_add A E
           _=K/s:=by dsimp only [K];ring
    have square:=square_from_tail (q:=q) (hasSum_absolute_mass_difference (p n) n) (fun k=>abs_nonneg _) step
    have sq:q 0^2=(a n-b n)^2:=by simp [q,sq_abs]
    rw [sq] at square
    rw [mul_pow]
    have eq:((n:ℝ)^α)^2/s=(n:ℝ)^(5/91:ℝ):=by
      rw [←Real.rpow_mul_natCast np.le]
      dsimp only [s]
      rw [←Real.rpow_sub np]
      congr 1;norm_num [α]
    calc _≤((n:ℝ)^α)^2*(2*(K/s)*tailL1 (p n) n):=mul_le_mul_of_nonneg_left square (sq_nonneg _)
         _=2*K*(((n:ℝ)^α)^2/s*tailL1 (p n) n):=by ring
         _=_:=by rw [eq]
  have sqLimit:=squeeze_zero' (Eventually.of_forall (fun n:ℕ=>sq_nonneg ((n:ℝ)^α*(fullVolumeMass (p n) n-fullVolumeMass critical n)))) bounded dom
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Function.comp_def,α] using (Real.continuous_sqrt.tendsto 0).comp sqLimit

theorem moving_critical_atom_amplitude {c κ:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (p:ℕ→Icc (0:ℝ) 1)(small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0))
    (amp:Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 κ)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass (p n) n) atTop (𝓝 κ):=by
  have h:=(log_free_critical_atom_difference cp lim p small).add amp
  simpa only [mul_sub,sub_add_cancel,zero_add] using h

#print axioms square_from_tail
#print axioms log_free_critical_atom_difference
#print axioms moving_critical_atom_amplitude
end KiwiLean.R404.Triangular.BoardExposure