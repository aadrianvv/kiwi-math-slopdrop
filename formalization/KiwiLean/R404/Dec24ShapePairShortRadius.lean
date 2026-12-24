import KiwiLean.R404.Dec24ShapePairAtomRead
import KiwiLean.R404.Dec24ShapeUniformShortModulus
import KiwiLean.R404.Dec24ShapeWeightedAtoms

/-! The exact-mass spatial pair read below a small dyadic radius costs
only the *ordinary* small-radius mass times the actual squared empirical
mass. The estimate is simultaneous over all pair tests of norm ≤1. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

def shapePairTerminal (h:(ShapeXY×ShapeXY)→ᵇℝ) (p:Set.Icc (0:ℝ) 1) (R:ℝ) (J n:ℕ) : ℝ :=
  ∫ω in {ω:Config|clusterVolume ω=(n:ℕ∞)} ∩ {ω|(J:ℝ≥0∞)≤clusterRadius ω},
    KiwiLean.R404.Shape.pairEval h (exactShapeEmpirical R ω) ∂siteLaw p

theorem shapePair_small_raw (h:(ShapeXY×ShapeXY)→ᵇℝ) (hn:‖h‖≤1) (p:Set.Icc (0:ℝ) 1)
    {R b:ℝ} (rp:0<R) (J n:ℕ) (_bp:0≤b) (bound:(n:ℝ)/R^volumeExponent ≤ b):
    |shapePairAtom h p R n-shapePairTerminal h p R J n| ≤ b^2*|fullVolumeMass p n-lastShellMass p (J:ℝ) n|:=by
  let A:={ω:Config|clusterVolume ω=(n:ℕ∞)}
  let E:=A∩{ω:Config|(J:ℝ≥0∞)≤clusterRadius ω}
  let g (ω:Config):=KiwiLean.R404.Shape.pairEval h (exactShapeEmpirical R ω)
  have am:MeasurableSet A:=(measurableSet_singleton (n:ℕ∞)).preimage measurable_clusterVolume
  have em:MeasurableSet E:=am.inter (measurableSet_le measurable_const measurable_clusterRadius)
  have es:E⊆A:=inter_subset_left
  have hh (ω:Config)(hw:ω∈A):‖g ω‖≤b^2:=by
    have H:=KiwiLean.R404.Shape.pairEval_norm_le h (exactShapeEmpirical R ω)
    rw [exactShapeEmpirical_mass hw,NNReal.coe_mul,Real.coe_toNNReal _ (Real.rpow_nonneg rp.le _),
      NNReal.coe_natCast,Real.rpow_neg rp.le,←div_eq_inv_mul] at H
    exact H.trans ((mul_le_of_le_one_right (sq_nonneg _) hn).trans (pow_le_pow_left₀ (by positivity) bound 2))
  have gi:IntegrableOn g A (siteLaw p):=Integrable.of_bound
    ((KiwiLean.R404.Shape.continuous_pairEval h).measurable.comp (measurable_exactShapeWeakEmpirical R)).aestronglyMeasurable
    (b^2) ((ae_restrict_mem (μ:=siteLaw p) am).mono hh)
  have lm:(siteLaw p).real E=lastShellMass p (J:ℝ) n:=by rw [lastShell_eq_exactRadiusMass];rfl
  change |(∫ω in A,g ω ∂siteLaw p)-(∫ω in E,g ω ∂siteLaw p)|≤_
  rw [←setIntegral_sdiff em gi es]
  have H:=norm_setIntegral_le_of_norm_le_const (μ:=siteLaw p) (s:=A\E) (f:=g)
    (C:=b^2) (by finiteness) (fun ω hw=>hh ω hw.1)
  rw [Real.norm_eq_abs,measureReal_sdiff es em,lm] at H
  exact H.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))

theorem shapePairTerminal_eq_poly (h:(ShapeXY×ShapeXY)→ᵇℝ) (p:Set.Icc (0:ℝ) 1) {R T:ℝ} (rp:0<R)
    (supp:∀x:Fin 2→Site,x∉shapeTupleBox 2 R T → h (RecordCross.areaPoint R (x 0),RecordCross.areaPoint R (x 1))=0)
    (J:ℕ):shapePairTerminal h p R J = markedPolyAtom p (J:ℝ) (shapeTupleBox 2 R T) (shapePairWeight h R):=by
  funext n
  let S:=shellFiber (terminalShell clusterRadius (J:ℝ)) clusterVolume n
  have events:S={ω:Config|clusterVolume ω=(n:ℕ∞)}∩{ω|(J:ℝ≥0∞)≤clusterRadius ω}:=by
    ext ω
    constructor
    · intro hw;exact ⟨hw.2,by simpa only [Set.mem_ofPred_eq,ENNReal.ofReal_natCast] using hw.1.1⟩
    · intro hw;exact ⟨⟨by simpa only [Set.mem_ofPred_eq,ENNReal.ofReal_natCast] using hw.2,
        (finite_radius_iff_finite_volume ω).mpr (hw.1.symm ▸ ENat.natCast_ne_top n)⟩,hw.1⟩
  change (∫ω in _,_ ∂siteLaw p)=(∫ω in S,_ ∂siteLaw p)
  rw [←events]
  exact setIntegral_congr_fun (shellFiber_measurable (terminalShell_measurable measurable_clusterRadius _) measurable_clusterVolume n)
    (fun ω hw=>(shapePoly_pair_exact
      (Set.encard_ne_top_iff.mp (by change clusterVolume ω≠⊤;rw [show clusterVolume ω=(n:ℕ∞) from hw.2];simp)) rp h supp).symm)

theorem uniform_pair_submass {lam a b:ℝ} (P:NearCriticalSpatialPath lam)
    (scalar:HasWindowShellEstimates P) (ap:0<a) (bp:0≤b) :
    ∃q C:ℝ,0<q ∧ 0≤C ∧ ∀ᶠ R:ℝ in atTop,∀{η:ℝ},0<η→η≤1→∀N:ℕ,(2:ℝ)^N≤η*R→
      ∀n:ℕ,2≤n→a*R^volumeExponent≤(n:ℝ)→(n:ℝ)≤b*R^volumeExponent→
      ∀(h:(ShapeXY×ShapeXY)→ᵇℝ),‖h‖≤1→R^(armExponent+volumeExponent)*
        |shapePairAtom h (P.p R) R n-shapePairTerminal h (P.p R) R (2^N) n|≤C*η^q:=by
  let φ:Fin 0→(ℝ×ℝ)→ᵇℝ≥0:=Fin.elim0
  obtain ⟨q,C,qp,C0,raw⟩:=uniform_marked_submass P scalar ap bp φ
  refine ⟨q,b^2*C,qp,mul_nonneg (sq_nonneg _) C0,?_⟩
  filter_upwards [raw,eventually_gt_atTop (0:ℝ)] with R H Rp
  intro η ηp η1 N NR n n2 lo hi h hh
  have scalar' := H ηp η1 N NR n n2 lo hi
  have first:markedAtom φ (P.p R) R n=fullVolumeMass (P.p R) n:=by
    simp [markedAtom,φ,shapeTestProd,fullVolumeMass]
  have second:markedRadiusAtom φ (P.p R) R (2^N) n=lastShellMass (P.p R) ((2^N:ℕ):ℝ) n:=by
    rw [lastShell_eq_exactRadiusMass];simp [markedRadiusAtom,φ,shapeTestProd,exactRadiusMass]
  rw [first,second] at scalar'
  have sm:=shapePair_small_raw h hh (P.p R) Rp (2^N) n bp ((div_le_iff₀ (Real.rpow_pos_of_pos Rp _)).mpr hi)
  apply (mul_le_mul_of_nonneg_left sm (Real.rpow_nonneg Rp.le _)).trans
  rw [mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left scalar' (sq_nonneg _)

#print axioms uniform_pair_submass
#print axioms shapePairTerminal_eq_poly
end KiwiLean.R404.Triangular
end
