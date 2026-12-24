import KiwiLean.R404.Dec23ScaleTailSqueeze
/-! Remove a microscopic one-arm normalization that need not itself have a
published tilted limit. A second pair of nearby sites uses precisely the
same inner-arm factor as the desired k-point function. Its absolute scale
can be calibrated to criticality as the pair separation tends to zero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Filter Real Metric
open scoped Topology Classical

theorem finite_ratios_remove_gate {I:Type*}{l:Filter I} [NeBot l](T B g:I→ℝ)(k:ℕ)
    {c A:ℝ}(cp:0<c)(Ap:0<A)(base:∀ᶠ i in l,c≤B i ∧ 0<g i ∧ g i≤A)
    (top:∃u:ℝ,Tendsto (fun i=>T i/(g i)^k) l (𝓝 u))
    (pair:∃v:ℝ,Tendsto (fun i=>B i/(g i)^2) l (𝓝 v)):
    ∃w:ℝ,Tendsto (fun i=>(T i)^2/(B i)^k) l (𝓝 w):=by
  obtain ⟨u,U⟩:=top
  obtain ⟨v,V⟩:=pair
  have vp:0<v:=by
    apply (div_pos cp (pow_pos Ap 2)).trans_le (ge_of_tendsto V ?_)
    filter_upwards [base] with i h
    apply (div_le_div_iff₀ (pow_pos Ap 2) (pow_pos h.2.1 2)).mpr
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.2.1.le h.2.2 2) cp.le).trans (mul_le_mul_of_nonneg_right h.1 (sq_nonneg _))
  refine ⟨u^2/v^k,((U.pow 2).div (V.pow k) (pow_ne_zero _ vp.ne')).congr' ?_⟩
  filter_upwards [base] with i h
  change (T i/g i^k)^2/(B i/g i^2)^k=T i^2/B i^k
  rw [div_pow,div_pow,←pow_mul,←pow_mul,Nat.mul_comm k 2]
  exact div_div_div_cancel_right₀ (pow_ne_zero _ h.2.1.ne') _ _

theorem anchored_nonnegative_limit {I S:Type*}{l:Filter I} [NeBot l](T:I→ℝ)(B:S→I→ℝ)(k:ℕ)
    {M c:ℝ}(cp:0<c)(_M0:0≤M)(bound:∀ᶠ i in l,0≤T i ∧ T i≤M)
    (cofinal:∀δ:ℝ,0<δ→∃h:S,(∀ᶠ i in l,|B h i-c|<δ) ∧ ∃v:ℝ,Tendsto (fun i=>T i^2/(B h i)^k) l (𝓝 v)):
    ∃v:ℝ,Tendsto T l (𝓝 v):=by
  let e:=fun j:ℕ=>(j:ℝ)⁻¹
  have ez:Tendsto e atTop (𝓝 0):=RecordCross.nat_inv_for_squeeze
  obtain ⟨v,V⟩:=RecordCross.scalar_limit_from_filter_balls (l:=l) (fun i=>T i^2) e ez (by
    intro j jp
    let ε:ℝ:=e j/(2*(M^2+1))
    have ev:0<e j:=inv_pos.mpr (Nat.cast_pos.mpr jp)
    have εp:0<ε:=by dsimp only [ε];positivity
    let f:=fun r:ℝ=>1-c^k/r^k
    have cnt:ContinuousAt f c:=continuousAt_const.sub (continuousAt_const.div (continuousAt_id.pow k) (pow_ne_zero _ cp.ne'))
    have fc:f c=0:=by dsimp only [f];rw [div_self (pow_ne_zero _ cp.ne'),sub_self]
    obtain ⟨δ,dp,D⟩:=Metric.continuousAt_iff.mp cnt ε εp
    obtain ⟨h,close,w,W⟩:=cofinal δ dp
    have cmp:Tendsto (fun i=>T i^2/(B h i)^k*c^k) l (𝓝 (w*c^k)):=W.mul_const _
    refine ⟨w*c^k,?_⟩
    filter_upwards [bound,close,Metric.tendsto_nhds.mp cmp (e j/2) (half_pos ev)] with i hi bi wi
    have fsmall:|f (B h i)|<ε:=by simpa only [Real.dist_eq,fc,sub_zero] using D (show dist (B h i) c<δ from bi)
    have sm:|T i^2-T i^2/(B h i)^k*c^k|≤M^2*ε:=by
      have eq:T i^2-T i^2/(B h i)^k*c^k=T i^2*f (B h i):=by dsimp only [f];ring
      rw [eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ hi.1 hi.2 2) fsmall.le (abs_nonneg _) (sq_nonneg _)
    have budget:M^2*ε≤e j/2:=by
      have E:(2*(M^2+1))*ε=e j:=by dsimp only [ε];field_simp
      nlinarith only [E,εp]
    exact (abs_sub_le (T i^2) (T i^2/(B h i)^k*c^k) (w*c^k)).trans (by rw [Real.dist_eq] at wi;linarith only [sm,budget,wi]))
  refine ⟨Real.sqrt v,(Real.continuous_sqrt.continuousAt.tendsto.comp V).congr' ?_⟩
  exact bound.mono (fun i h=>Real.sqrt_sq h.1)

theorem ratios_and_short_pair_suffice {I S:Type*}{l:Filter I} [NeBot l](T:I→ℝ)(B g:S→I→ℝ)(k:ℕ)
    {M c:ℝ}(cp:0<c)(M0:0≤M)(bound:∀ᶠ i in l,0≤T i ∧ T i≤M)
    (cal:∀δ:ℝ,0<δ→∃h:S,(∀ᶠ i in l,|B h i-c|<δ) ∧ ∃A:ℝ,0<A ∧ (∀ᶠ i in l,0<g h i ∧ g h i≤A)
      ∧ (∃u:ℝ,Tendsto (fun i=>T i/(g h i)^k) l (𝓝 u)) ∧ ∃v:ℝ,Tendsto (fun i=>B h i/(g h i)^2) l (𝓝 v)):
    ∃v:ℝ,Tendsto T l (𝓝 v):=by
  apply anchored_nonnegative_limit T B k cp M0 bound
  intro δ dp
  obtain ⟨h,close,A,Ap,gp,u,v⟩:=cal (min δ (c/2)) (lt_min dp (half_pos cp))
  refine ⟨h,close.mono (fun _ x=>x.trans_le (min_le_left _ _)),?_⟩
  apply finite_ratios_remove_gate T (B h) (g h) k (half_pos cp) Ap _ u v
  filter_upwards [close,gp] with i cl gi
  have low:-(c/2)<B h i-c:=(abs_lt.mp (cl.trans_le (min_le_right _ _))).1
  exact ⟨by linarith only [low],gi⟩

#print axioms finite_ratios_remove_gate
#print axioms ratios_and_short_pair_suffice
end KiwiLean.R404.Triangular.PeriodicPlateau
