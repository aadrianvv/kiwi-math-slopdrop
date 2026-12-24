import KiwiLean.R404.Dec24ShapePairTerminalVanish
import KiwiLean.R404.Dec24ShapeDiagonalCutoffs
import KiwiLean.R404.Dec24ShapeGoodCutoffTests

/-! The exact original pair cutoff count in a true cluster has uniformly
negligible scaled single-mass atoms for a suitable microscopic cutoff
test. The choice of dyadic radius and spatial tolerance is made in that
order, before the observation site or lattice mass is chosen. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ShapeMicroscopic
open Set Filter MeasureTheory ProbabilityTheory Finset Function Metric
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology
open RectangleCrossing

private theorem finiteBox_of_axial_ball {R T b:ℝ} (rp:0<R) (th:b≤T) {x:Site}
    (mem:RecordCross.areaPoint R x∈closedBall 0 b):x∈shapeSiteBox R T:=by
  have hh:=Metric.mem_closedBall.mp mem
  have z0:RecordCross.areaPoint R 0=0:=by rw [RecordCross.areaPoint_coordinates]; simp
  rw [←z0,dist_comm (RecordCross.areaPoint R x),RecordCross.areaPoint_dist rp] at hh
  change x∈(finite_latticeBox (T*R)).toFinset
  apply (finite_latticeBox _).mem_toFinset.mpr
  change (siteRadius x:ℝ) ≤ T*R
  simpa only [latticeDist,sub_zero] using (div_le_iff₀ rp).mp (hh.trans th)

theorem shapeDiagonalCutoff_box {K:ℝ}(k:ℕ)(cover:(k:ℝ)+1≤euclideanCutoffBoxScale K)(j:ℕ)
    {R:ℝ}(rp:0<R)(x:Fin 2→Site)(out:x∉shapeTupleBox 2 R (euclideanCutoffBoxScale K)):
    shapeDiagonalCutoff k j (RecordCross.areaPoint R (x 0),RecordCross.areaPoint R (x 1))=0:=by
  by_contra ht
  have sub:=shapeDiagonalCutoff_support_subset k j ht
  apply out
  apply Fintype.mem_piFinset.mpr
  intro i
  fin_cases i
  · exact finiteBox_of_axial_ball rp cover sub.1
  · exact finiteBox_of_axial_ball rp cover sub.2

private theorem diag_tuple_off (k:ℕ):∀ᵐ y:Fin 2→ShapeXY ∂volume,
    Tendsto (fun j=>shapeDiagonalCutoff k j (y 0,y 1)) atTop (𝓝 0):=by
  filter_upwards [ae_anchoredCoordinates_injective 2] with y hi
  have hh:y 0≠y 1:=by
    intro eqn
    have H:Fin.cons (α:=fun _=>ShapeXY) (0:ShapeXY) y (0:Fin 2).succ=Fin.cons (α:=fun _=>ShapeXY) 0 y (1:Fin 2).succ:=by simpa only [Fin.cons_succ] using eqn
    have := Fin.succ_injective _ (hi H)
    exact (by decide : (0:Fin 2)≠1) this
  exact tendsto_const_nhds.congr' ((shapeDiagonalCutoff_offdiag (z:=(y 0,y 1)) hh k).mono (fun j hj=>hj.symm))

theorem diagonal_exact_scaled {lam a b:ℝ} (P:NearCriticalSpatialPath lam)
    (sides:∀s:ℕ,0<s→CrosscutTwoSides s)(fisher:UniformOrdinaryFisher P.p)
    (scalar:HasWindowShellEstimates P) (ap:0<a)(bp:0≤b)
    (arm:∀L:ℝ,∃K≥L,∃A≥0,∀ᶠ R:ℝ in atTop,∀l:ℕ,0<l→(l:ℝ)≤euclideanCutoffBoxScale K*R/2→
      (siteLaw (P.p R)).real {ω|(l:ℝ≥0∞)≤clusterRadius ω}≤A*(l:ℝ)^(-armExponent)) (k:ℕ) :
    ∀ε>0,∀ᶠ j:ℕ in atTop,∀ᶠ R:ℝ in atTop,∀n:ℕ,2≤n→a*R^volumeExponent≤(n:ℝ)→
      (n:ℝ)≤b*R^volumeExponent→R^(armExponent+volumeExponent)*|shapePairAtom (shapeDiagonalCutoff k j) (P.p R) R n|≤ε:=by
  obtain ⟨K,Kb,A,A0,armR⟩:=arm ((k:ℝ)+1)
  have K0:0≤K:=by linarith only [Kb,(Nat.cast_nonneg k : 0≤(k:ℝ))]
  have cover:(k:ℝ)+1≤euclideanCutoffBoxScale K:=Kb.trans ((by linarith only [K0]:K≤2*K).trans (le_max_right _ _))
  obtain ⟨q,C,qp,C0,short⟩:=uniform_pair_submass P scalar ap bp
  intro ε ep
  obtain ⟨η,ηp,η1,sm⟩:=KiwiLean.R404.Shape.choose_small_fraction C0 qp (half_pos ep)
  have terminal:=pair_terminal_vanish P sides fisher A0 armR (shapeDiagonalCutoff k) (shapeDiagonalCutoff_range k)
    (diag_tuple_off k) (fun j _ rp=>shapeDiagonalCutoff_box k cover j rp) ηp (ε/2) (half_pos ep)
  filter_upwards [terminal] with j ter
  filter_upwards [ter,short,eventually_ge_atTop (4/η)] with R terR shortR Rbig
  have R4:4≤η*R:=by have H:=(div_le_iff₀ ηp).mp Rbig; linarith only [H]
  have Rp:0<R:=(div_pos (by norm_num) ηp).trans_le Rbig
  obtain ⟨N,s,sp,eq,lo,hi,sR⟩:=KiwiLean.R404.Shape.dyadic_fisher_radius ηp η1 R4
  intro n n2 nl nh
  have norm:‖shapeDiagonalCutoff k j‖≤1:=by
    apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
    intro z;rw [Real.norm_eq_abs,abs_of_nonneg (shapeDiagonalCutoff_range k j z).1];exact (shapeDiagonalCutoff_range k j z).2
  have short' := shortR ηp η1 N lo n n2 nl nh (shapeDiagonalCutoff k j) norm
  rw [←eq] at short'
  have long := terR s sp sR hi n
  let g:=shapePairAtom (shapeDiagonalCutoff k j) (P.p R) R n
  let t:=shapePairTerminal (shapeDiagonalCutoff k j) (P.p R) R (4*s) n
  let z:=R^(armExponent+volumeExponent)
  have z0:0≤z:=Real.rpow_nonneg Rp.le _
  have sub0: |g|≤|g-t|+|t|:=by simpa only [sub_add_cancel] using abs_add_le (g-t) t
  change z*|g-t|≤C*η^q at short'
  change z*|t|≤ε/2 at long
  have both:=mul_le_mul_of_nonneg_left sub0 z0
  change z*|g|≤ε
  rw [mul_add] at both
  linarith only [both,short',sm,long]

#print axioms diagonal_exact_scaled
end KiwiLean.R404.Triangular.ShapeMicroscopic
end
