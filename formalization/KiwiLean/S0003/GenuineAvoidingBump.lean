import KiwiLean.S0003.RiemannianTrialEnergy
import KiwiLean.S0003.RiemannianCoreSelection
import KiwiLean.S0003.SmoothAvoidingCore
import KiwiLean.S0003.LocalChartCutoff
import Mathlib.MeasureTheory.Measure.OpenPos
/-! An actual nonzero, bounded-energy smooth bump away from any proper
closed obstacle. It vanishes on an open neighborhood of that obstacle.
Its normalization in the true L² space is legitimate by full support. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Filter Metric MeasureTheory Manifold Function
open scoped ENNReal NNReal Manifold ContDiff Topology
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I:ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun (x:M)=>TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem genuine_avoiding_finite_bump (ν:Measure M) [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    (A:Set M) (closed:IsClosed A) (o:M) (outside:o∉A):
    ∃ z:Lp ℝ 2 ν, z≠0 ∧ ∃s,(z,s)∈smoothAvoidingEpigraph I ν A:=by
  classical
  let e:=extChartAt I o
  have inv:e.symm (e o)=o:=e.left_inv (mem_extChartAt_source o)
  obtain ⟨R,K,L,rp,_,lp,rt,_,bk,_,_⟩:=bounded_physical_chart_core (I:=I) o
  have hf:e.symm ⁻¹' Aᶜ∈𝓝 (e o):=
    (continuousAt_extChartAt_symm (I:=I) o).preimage_mem_nhds
      (closed.isOpen_compl.mem_nhds (show e.symm (e o)∉A by rwa [inv]))
  obtain ⟨r,r0,ri⟩:=Metric.mem_nhds_iff.mp (Filter.inter_mem hf (ball_mem_nhds (e o) (by linarith:0<2*R)))
  let C:=closedBall (e o) (r/2)
  have ss:C⊆ball (e o) r:=closedBall_subset_ball (by linarith)
  have good (x:E) (hx:x∈C):e.symm x∉A ∧ x∈ball (e o) (2*R):=ri (ss hx)
  have ct:C⊆e.target:=fun x hx=>rt (good x hx).2
  obtain ⟨F,fc,fr,supp,one⟩:=exists_contDiff_support_eq_eq_one_iff (n:=1)
    (show IsOpen (ball (e o) (r/2)) from isOpen_ball) (show IsClosed ({e o}:Set E) from isClosed_singleton)
    (singleton_subset_iff.mpr (mem_ball_self (by linarith : 0<r/2)))
  have out:∀x∉C,F x=0:=by
    intro x nx
    apply notMem_support.mp
    rw [supp]
    exact fun hx=>nx (ball_subset_closedBall hx)
  have cc:IsCompact C:=isCompact_closedBall _ _
  let Q:=e.symm '' C
  have qc:IsCompact Q:=cc.image_of_continuousOn ((continuousOn_extChartAt_symm o).mono ct)
  let f:=chartTrial I o F
  have sm:ContMDiff I 𝓘(ℝ,ℝ) 1 f:=chartTrial_smooth o fc cc ct out
  have vanish:∀p∉Q,f p=0:=fun _ hp=>chartTrial_vanishes o F out hp
  have cs:HasCompactSupport f:=HasCompactSupport.intro qc vanish
  have mf:MemLp f 2 ν:=sm.continuous.memLp_of_hasCompactSupport cs
  have fo:f o=1:=by
    have read:=chartTrial_exact (I:=I) o F (mem_extChartAt_target (I:=I) o)
    rw [inv] at read
    exact read.trans ((one _).mp (mem_singleton _))
  have fp:mf.toLp f≠0:=by
    intro z
    have b:⇑(mf.toLp f)=ᵐ[ν] (0:M→ℝ):=by rw [z];exact Lp.coeFn_zero ℝ 2 ν
    have a:f=ᵐ[ν] (0:M→ℝ):=mf.coeFn_toLp.symm.trans b
    have zz:=Measure.eq_of_ae_eq a sm.continuous continuous_const
    have :=congrFun zz o
    simp [fo] at this
  have fc':Continuous (fun x:E=>‖fderiv ℝ F x‖^2):=(fc.continuous_fderiv one_ne_zero).norm.pow 2
  have cne:C.Nonempty:=⟨e o,mem_closedBall_self (by linarith)⟩
  obtain ⟨x,_,maxi⟩:=cc.exists_isMaxOn cne fc'.continuousOn
  let h:=fun _:M=>(L:ℝ)^2*‖fderiv ℝ F x‖^2
  have grad (p:M):‖mvfderiv I f p‖^2≤h p:=by
    by_cases q:p∈Q
    · obtain ⟨y,hy,rfl⟩:=q
      have b:=trial_chart_gradient o fc (e.map_target (ct hy)) (by exact_mod_cast lp.le) (by exact_mod_cast bk y (good y hy).2)
      change ‖mvfderiv I f (e.symm y)‖^2≤(L:ℝ)^2*‖fderiv ℝ F (e (e.symm y))‖^2 at b
      rw [e.right_inv (ct hy)] at b
      exact b.trans (mul_le_mul_of_nonneg_left (maxi hy) (sq_nonneg _))
    · have eq:f=ᶠ[𝓝 p] fun _=>0:=by
        filter_upwards [qc.isClosed.isOpen_compl.mem_nhds q] with z hz
        exact vanish z hz
      rw [trial_mvfderiv_congr eq,mvfderiv_const,ContinuousLinearMap.opNorm_zero]
      dsimp only [h]
      simpa only [zero_pow (by decide : 2≠0)] using mul_nonneg (sq_nonneg (L:ℝ)) (sq_nonneg ‖fderiv ℝ F x‖)
  refine ⟨mf.toLp f,fp,_,f,h,mf,sm,integrable_const _,grad,rfl,le_rfl,Qᶜ,qc.isClosed.isOpen_compl,?_,?_⟩
  · intro p hp q
    obtain ⟨y,hy,rfl⟩:=q
    exact (good y hy).1 hp
  · exact fun p hp=>vanish p hp

#print axioms genuine_avoiding_finite_bump
end KiwiLean.S0003

