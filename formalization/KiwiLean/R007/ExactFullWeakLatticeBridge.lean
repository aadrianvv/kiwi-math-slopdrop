import KiwiLean.R007.ExactWeakPairBridge
import KiwiLean.R007.ExactSignedResidualBridge
import KiwiLean.R007.ExactWeakTruncationError
/-! Full two-lattice weak transfer; no support restriction, a priori
feasibility, boundedness or independence hypothesis is placed on either
outside charge.  Their signed normalized residuals are coordinates of
the jointly converging records. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal BoundedContinuousFunction

theorem whole_two_geometric_bridge {E Ω':Type*}{Ω:ℕ→Type*}
    [TopologicalSpace E][MeasurableSpace E][BorelSpace E]
    [∀j,MeasurableSpace (Ω j)][MeasurableSpace Ω']
    (μ:∀j,Measure (Ω j))[∀j,IsProbabilityMeasure (μ j)](ν:Measure Ω')[IsProbabilityMeasure ν]
    (X:∀j,Ω j→E)(Z:Ω'→E)(weak:TendstoInDistribution X atTop Z μ ν)
    (a b:ReserveSequence)(T U:∀j,Ω j→ℕ)(hmT:∀j,Measurable (T j))(hmU:∀j,Measurable (U j))
    (u v:C(E,ℝ))(F:E→ᵇℝ)
    (gu:∀j x,signedPosition a j (T j x)=u (X j x))
    (gv:∀j x,signedPosition b j (U j x)=v (X j x)):
    Tendsto (fun j=>∫x,F (X j x)*((a.sd j*residualMass (a.law j) (a.target j) (T j x))*
                      (b.sd j*residualMass (b.law j) (b.target j) (U j x))) ∂μ j) atTop
      (𝓝 (∫z,F (Z z)*(normalDensity (u (Z z))*normalDensity (v (Z z))) ∂ν)):=by
  let h:C(E,ℝ):=⟨fun x=>max |u x| |v x|,u.continuous.abs.max v.continuous.abs⟩
  let C:=normalDensity 0
  let B:=max (|a.cap| *|b.cap|) (|C| *|C|)
  have bp:0≤B:=(mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_max_left ..)
  let W(s:ReserveSequence)(j r:ℕ):ℝ:=s.sd j*residualMass (s.law j) (s.target j) r
  let w:=fun j (x:Ω j)=>W a j (T j x)*W b j (U j x)
  let z:=fun y:Ω'=>normalDensity (u (Z y))*normalDensity (v (Z y))
  have wm(j):AEStronglyMeasurable (w j) (μ j):=(((measurable_of_countable (W a j)).comp (hmT j)).mul
    ((measurable_of_countable (W b j)).comp (hmU j))).aestronglyMeasurable
  have zm:AEStronglyMeasurable z ν:=
    (((boundedNormal.compContinuous u).continuous.mul (boundedNormal.compContinuous v).continuous).aemeasurable.comp_aemeasurable weak.aemeasurable_limit).aestronglyMeasurable
  have wb(j)(x:Ω j):‖w j x‖≤B:=by
    unfold w;rw[norm_mul]
    exact (mul_le_mul ((a.residual_cap j _).trans (le_abs_self _)) ((b.residual_cap j _).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)).trans (le_max_left ..)
  have zb(y:Ω'):‖z y‖≤B:=by
    unfold z;rw[norm_mul]
    exact (mul_le_mul ((normal_density_bound _).trans (le_abs_self C)) ((normal_density_bound _).trans (le_abs_self C))
      (norm_nonneg _) (abs_nonneg _)).trans (le_max_right ..)
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let η:=ε/(4*(1+‖F‖*B))
  have den:0<1+‖F‖*B:=by positivity
  have ηp:0<η:=div_pos ep (mul_pos (by norm_num) den)
  have cost:‖F‖*B*η<ε/3:=by
    have H:=mul_lt_mul_of_pos_right (show ‖F‖*B<1+‖F‖*B by linarith) ηp
    have prod:(1+‖F‖*B)*η=ε/4:=by dsimp only[η];field_simp [den.ne']
    linarith
  obtain ⟨R,Rz,Rn⟩:=weak_record_tail μ ν X Z weak h ηp
  let r:=tailRamp h R
  let F':E→ᵇℝ:=F*(1-r)
  let K:ℝ:=(R:ℝ)+1
  have gl:∀ᶠ j in atTop,∀x,F' (X j x)≠0→T j x≤a.target j ∧ U j x≤b.target j ∧
      latticePosition a j (T j x)=u (X j x) ∧ latticePosition b j (U j x)=v (X j x) ∧
      u (X j x)∈Icc (-K) K ∧ v (X j x)∈Icc (-K) K:=by
    filter_upwards [signed_position_local a K zero_lt_one,signed_position_local b K zero_lt_one] with j A D
    intro x nx
    have H:h (X j x)<K:=by
      by_contra! h'
      have e:=tailRamp_full h h'
      apply nx;change F (X j x)*(1-tailRamp h R (X j x))=0;rw[e];ring
    have p:|u (X j x)|≤K:=(le_max_left ..).trans H.le
    have q:|v (X j x)|≤K:=(le_max_right ..).trans H.le
    have ft:=(A (T j x) (by rwa[gu])).1
    have fu:=(D (U j x) (by rwa[gv])).1
    refine ⟨ft,fu,?_,?_,abs_le.mp p,abs_le.mp q⟩
    · rw[←gu];unfold signedPosition latticePosition;rw[Nat.cast_sub ft]
    · rw[←gv];unfold signedPosition latticePosition;rw[Nat.cast_sub fu]
  have H:=compact_two_geometric_bridge μ ν X Z weak a b T U hmT hmU u v F' _ isCompact_Icc gl
  have D:=Metric.tendsto_nhds.mp H (ε/3) (by positivity)
  have J:=truncation_price_error ν (fun x=>F (Z x)) z (fun x=>r (Z x)) ‖F‖ B
    ((F.continuous.aemeasurable.comp_aemeasurable weak.aemeasurable_limit).aestronglyMeasurable) zm
    ((r.continuous.aemeasurable.comp_aemeasurable weak.aemeasurable_limit).aestronglyMeasurable)
    (fun x=>F.norm_coe_le_norm _) zb (fun x=>tailRamp_mem ..)
  filter_upwards [Rn,D] with j hn hj
  have I:=truncation_price_error (μ j) (fun x=>F (X j x)) (w j) (fun x=>r (X j x)) ‖F‖ B
    ((F.continuous.aemeasurable.comp_aemeasurable (weak.forall_aemeasurable j)).aestronglyMeasurable) (wm j)
    ((r.continuous.aemeasurable.comp_aemeasurable (weak.forall_aemeasurable j)).aestronglyMeasurable)
    (fun x=>F.norm_coe_le_norm _) (wb j) (fun x=>tailRamp_mem ..)
  let A:=∫x,F (X j x)*w j x ∂μ j
  let A':=∫x,F' (X j x)*w j x ∂μ j
  let Z₀:=∫x,F (Z x)*z x ∂ν
  let Z':=∫x,F' (Z x)*z x ∂ν
  change dist A Z₀<ε
  change dist A' Z'<ε/3 at hj
  change |A-A'|≤‖F‖*B*(∫x,r (X j x) ∂μ j) at I
  change |Z₀-Z'|≤‖F‖*B*(∫x,r (Z x) ∂ν) at J
  have a₀:dist A A'<ε/3:= (I.trans (mul_le_mul_of_nonneg_left hn.le (mul_nonneg (norm_nonneg _) bp))).trans_lt cost
  have z₀:dist Z₀ Z'<ε/3:= (J.trans (mul_le_mul_of_nonneg_left Rz.le (mul_nonneg (norm_nonneg _) bp))).trans_lt cost
  have tri:=dist_triangle A A' Z₀
  have tri':=dist_triangle A' Z' Z₀
  rw[dist_comm Z' Z₀] at tri';linarith

#print axioms whole_two_geometric_bridge
end KiwiLean.R007.BlockFourier.MacroBridge
