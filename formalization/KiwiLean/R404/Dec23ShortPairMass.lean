import KiwiLean.R404.TriangularArmProbabilityBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! Honest mass cost for deleting nearby root--cell pairs. This only counts
actual signed Bernoulli pairs in the same component, so the estimate also
applies before one has discarded the supercritical infinite component. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Finset
open scoped ENNReal Classical Topology BigOperators

def sameClusterPair (x y:Site):Set Config:={ω|Walk (openSites ω) x y}

theorem measurable_sameClusterPair (x y:Site):MeasurableSet (sameClusterPair x y):=
  measurableSet_walk (fun z=>(measurableSet_singleton true).preimage (measurable_pi_apply z)) x y

theorem connected_pair_near_price (p:Icc (0:ℝ) 1)(x y:Site){L:ℕ}{K:ℝ}(K0:0≤K)(near:latticeDist x y≤L)
    (arms:∀z:Site,∀k:ℕ,0<k→k≤L→(siteLaw p).real (fullPlaneArm z k)≤K*(k:ℝ)^(-armExponent)):
    (siteLaw p).real (sameClusterPair x y)≤armPairConstant K*(1+(latticeDist x y:ℝ))^(-(2*armExponent)):=by
  let d:=latticeDist x y
  have E:sameClusterPair x y⊆fullPlaneArm x d ∩ fullPlaneArm y d:=by
    intro ω path
    exact ⟨⟨y,le_rfl,path⟩,⟨x,(latticeDist_comm x y).le,path.symm⟩⟩
  exact (measureReal_mono E (measure_ne_top (siteLaw p) _)).trans
    (fullPlaneArm_pair_decay p K0 x y d (Nat.div_le_self _ 4) (fun u k kp kd=>arms u k kp (kd.trans near)))

def nearRootPairs (I W:Finset Site)(L:ℕ)(ω:Config):ℝ:=
  ∑ x∈I,∑ y∈W.filter (fun y=>latticeDist x y≤L),(sameClusterPair x y).indicator (fun _=>(1:ℝ)) ω

theorem integral_nearRootPairs (I W:Finset Site)(p:Icc (0:ℝ) 1)(L:ℕ){K:ℝ}(K0:0≤K)
    (arms:∀z:Site,∀k:ℕ,0<k→k≤L→(siteLaw p).real (fullPlaneArm z k)≤K*(k:ℝ)^(-armExponent)):
    (∫ω,nearRootPairs I W L ω ∂siteLaw p)≤(I.card:ℝ)*(armPairConstant K*(8*((L:ℝ)+1)^(2-2*armExponent))):=by
  let μ:=siteLaw p
  let A:=fun x=>W.filter (fun y=>latticeDist x y≤L)
  have J (x y:Site):Integrable ((sameClusterPair x y).indicator (fun _=>(1:ℝ))) μ:=
    (integrable_const 1).indicator (measurable_sameClusterPair x y)
  have one (x:Site):(∫ω,∑y∈A x,(sameClusterPair x y).indicator (fun _=>(1:ℝ)) ω ∂μ)≤
      armPairConstant K*(8*((L:ℝ)+1)^(2-2*armExponent)):=by
    rw [integral_finsetSum _ (fun y _=>J x y)]
    calc _≤∑y∈A x,armPairConstant K*(1+(latticeDist x y:ℝ))^(-(2*armExponent)):=
             Finset.sum_le_sum (fun y hy=>(integral_indicator_one (μ:=μ) (measurable_sameClusterPair x y)).le.trans (connected_pair_near_price p x y K0 (Finset.mem_filter.mp hy).2 arms))
         _=armPairConstant K*∑y∈A x,(1+(latticeDist x y:ℝ))^(-(2*armExponent)):=by rw [Finset.mul_sum]
         _≤_:=mul_le_mul_of_nonneg_left (lattice_decay_sum_le _ x L (fun _ hy=>(Finset.mem_filter.mp hy).2)) (armPairConstant_pos _).le
  unfold nearRootPairs
  rw [integral_finsetSum _ (fun x _=>integrable_finsetSum _ (fun y _=>J x y))]
  exact (Finset.sum_le_sum (fun x _=>one x)).trans_eq (by simp)

theorem normalized_short_pair_cost (I W:Finset Site)(p:Icc (0:ℝ) 1)(L:ℕ){K b R:ℝ}
    (K0:0≤K)(bp:0≤b)(rp:0<R)(size:(L:ℝ)+1≤b*R)
    (arms:∀z:Site,∀k:ℕ,0<k→k≤L→(siteLaw p).real (fullPlaneArm z k)≤K*(k:ℝ)^(-armExponent)):
    (R^(-volumeExponent))^2*(∫ω,nearRootPairs I W L ω ∂siteLaw p)≤
      (I.card:ℝ)/R^2*(armPairConstant K*8)*b^(2-2*armExponent):=by
  have m:=(integral_nearRootPairs I W p L K0 arms)
  have po:=Real.rpow_le_rpow (by positivity:0≤(L:ℝ)+1) size (by norm_num [armExponent]:0≤2-2*armExponent)
  rw [Real.mul_rpow bp rp.le] at po
  have e:R^(-volumeExponent)*R^(-volumeExponent)*R^(2-2*armExponent)=1/R^2:=by
    rw [←Real.rpow_add rp,←Real.rpow_add rp,show -volumeExponent + -volumeExponent + (2-2*armExponent)=-(2:ℝ) by norm_num [volumeExponent,armExponent],Real.rpow_neg rp.le,Real.rpow_two,one_div]
  calc _≤(R^(-volumeExponent))^2*((I.card:ℝ)*(armPairConstant K*(8*((L:ℝ)+1)^(2-2*armExponent)))):=
           mul_le_mul_of_nonneg_left m (sq_nonneg _)
       _≤(R^(-volumeExponent))^2*((I.card:ℝ)*(armPairConstant K*(8*(b^(2-2*armExponent)*R^(2-2*armExponent))))):=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
             (mul_le_mul_of_nonneg_left po (by norm_num)) (armPairConstant_pos _).le) (Nat.cast_nonneg _)) (sq_nonneg _)
       _= _:=by calc
         _=(I.card:ℝ)*(armPairConstant K*8)*b^(2-2*armExponent)*(R^(-volumeExponent)*R^(-volumeExponent)*R^(2-2*armExponent)):=by ring
         _= _:=by rw [e];ring

#print axioms connected_pair_near_price
#print axioms normalized_short_pair_cost
end KiwiLean.R404.Triangular.RecordCross
end
