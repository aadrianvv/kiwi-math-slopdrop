import KiwiLean.R033.OrthantColumn
/-! The finite-dimensional one-column shift with a bounded (not necessarily
normalized) variance. Enables a common strictly positive compact barrier
price even when the last white-noise cell is only partially present. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem bounded_column_price {ι:Type*} [Fintype ι] {μ:Measure (ι→ℝ)}
    {A:ι→ι→ℝ} (h:Centered μ A) (j:ι) (V:ℝ) (hd:A j j≤V)
    {a m C:ℝ} (ha:0<a)(hm:0≤m)(hC:0≤C)(hl:∀i,a≤A i j):
    Orthant id μ (fun _=>m)^2 ≤ exp ((((m+C)/a))^2*V)*Orthant id μ (fun _=>-C):=by
  classical
  let := h.law.isProbabilityMeasure
  obtain ⟨M,hM,he⟩:=gaussian_factor h.law h.mean h.covar
  rw [Measure.map_id] at he
  let c:ℝ:=(m+C)/a
  let v : ι→ℝ := fun i=>if i=j then c else 0
  have hc(i:ι):action A v i=c*A i j:=by simp [v,action]
  have hv : energy A v=c^2*A j j:=by simp [energy,hc,v,sq,mul_assoc]
  have cost : exp (energy A v)≤exp (c^2*V):=by
    rw [hv]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (sq_nonneg c))
  have s : (fun _=>m)-action A v≤(fun _=>-C):=by
    intro i;change m-action A v i≤-C;rw [hc]
    have H:=mul_le_mul_of_nonneg_left (hl i) (div_nonneg (add_nonneg hm hC) ha.le)
    rw [div_mul_cancel₀ _ ha.ne'] at H
    exact (by dsimp only [c];linarith only [H])
  have g:=gram_shift hM (fun _=>m) v
  rw [orthant_law (show AEMeasurable (applyRows M) (normal ι) by fun_prop),←he] at g
  have B:Orthant id μ ((fun _=>m)- action A v)≤Orthant id μ (fun _=>-C):=
    measureReal_mono (fun _ h'=>le_trans h' s)
  exact g.trans (mul_le_mul cost B measureReal_nonneg (exp_pos _).le)
#print axioms bounded_column_price
end KiwiLean.R033
