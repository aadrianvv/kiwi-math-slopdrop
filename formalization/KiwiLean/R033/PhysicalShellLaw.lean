import KiwiLean.R033.PhysicalFourBox
import KiwiLean.R033.OriginalFourReference
import KiwiLean.R033.ContinuousTwoZones
/-! Shell comparisons hold for the actual four signed reference processes
on the original coupled coefficient space. They are charged before
conditioning, via their exact joint Gaussian product law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM KiwiLean.P4b.Gauss
open scoped ENNReal
def physicalWall (F:FBM (1/2))(h:ℕ)(S:Set ℝ)(k:ℝ→ℝ):Set (Fin 3→DyadicWorld F):=
  coupledFour F (fun i z=>(z i).1) h (fun _=>S) (fun _=>k)
theorem physical_common_wall_law (F:FBM.{0} (1/2))(W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (ind:iIndepFun (fun (i:ℕ)(z:DyadicWorld F)=>z i) W)
    (noise:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))(h:ℕ):
    ∃Q:PathLaw (windowKernel 2 ((h:ℝ)+2)),∀S:Set ℝ,S.Nonempty→∀k:ℝ→ℝ,Continuous k→
    MeasurableSet (physicalWall F h S k) ∧
    (Measure.pi (fun _:Fin 3=>W)).real (physicalWall F h S k)=(Q.μ.real (below Q.X S k))^4:=by
  let e:=fun (i:ℕ)(v:DyadicWorld F)=>(v i).1
  have I:iIndepFun e W:=ind.comp (fun i (x:SignBlock F (2^i))=>x.1) (fun _=>measurable_fst)
  obtain ⟨Q,H⟩:=actual_coupled_four_law F W e I noise h
  refine ⟨Q,?_⟩
  intro S sn k ck
  obtain ⟨M,E⟩:=H (fun _=>S) (fun _=>k) (fun _=>sn) (fun _=>ck)
  exact ⟨M,E.trans (by simp only [fourEvents,Measure.real,Measure.pi_pi,ENNReal.toReal_pow,Finset.prod_const,Finset.card_univ,Fintype.card_fin])⟩

theorem physical_shell_comparison : ∃L:ℝ,0≤L ∧ ∀(F:FBM.{0} (1/2))(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    iIndepFun (fun (i:ℕ)(z:DyadicWorld F)=>z i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀{h:ℕ},2≤h→∀(S:Set ℝ),S.Nonempty→(∀x∈S,2≤exp x ∧ exp x≤(h:ℝ)+2)→
    ∀(f g:ℝ→ℝ),Continuous f→Continuous g→(∀x∈S,0≤g x)→
    ∀(s c:ℝ)(e:ℕ→ℝ),(∀j,0≤e j)→Summable e→
    (∀x∈S,f x≤g x+e (distanceZone x s)+e (distanceZone x c))→
    let V:=Measure.pi fun _:Fin 3=>W
    V.real (physicalWall F h S f)≤exp (L*∑'j:ℕ,e j)*V.real (physicalWall F h S g):=by
  obtain ⟨C,c0,U⟩:=continuous_two_zone_price
  refine ⟨4*C,mul_nonneg (by norm_num) c0,?_⟩
  intro F W _ ind noise h h2 S ne band f g cf cg gp s c e ep es elev
  obtain ⟨Q,H⟩:=physical_common_wall_law F W ind noise h
  dsimp only
  rw [(H S ne f cf).2,(H S ne g cg).2]
  have B:=U (by norm_num:0<(2:ℝ)) (by exact_mod_cast (show 2*2≤h+2 by omega)) Q S ne f g cf cg s c e ep es band gp elev
  apply (pow_le_pow_left₀ measureReal_nonneg B 4).trans_eq
  rw [mul_pow,←exp_nat_mul]
  congr 2
  norm_num
  ring
#print axioms physical_common_wall_law
#print axioms physical_shell_comparison
end KiwiLean.R033
