import KiwiLean.S0003.BallTwoCollarLocal
/-! Global lower input for genuinely separate coordinate charts. Neither
the far-apart centers nor the pulled-back tests are required to share a
global Euclidean chart. The ambient density is integrated only once. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped BigOperators
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_charted_capacity_floor {X ι:Type*} [MeasurableSpace X] (ξ:Measure X)
    (I:Finset ι) (m:ι→Set X) (ms:∀i∈I,MeasurableSet (m i))
    (dis:Set.Pairwise (↑I) (fun i j=>Disjoint (m i) (m j))) (g:X→ℝ) (gi:Integrable g ξ) (g0:∀x,0≤g x)
    (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β) (dim:Module.finrank ℝ H=β+2)
    (F:ι→H→ℝ) (sm:∀i∈I,ContDiff ℝ 1 (F i)) (a:ι→H) (e:ι→sphere (0:H) 1) (s:ι→ℝ) (sp:∀i∈I,0≤s i)
    {ρ L R ε Λ P:ℝ} (rp:0<ρ) (l50:50≤L) (ep:0<ε) (e1:ε≤1) (outer:2*(ρ*L)≤R) (Λ0:0≤Λ)
    (dom:∀i∈I,∀x∈(closedBall (a i) ρ ∪ closedBall (a i+s i • (e i:H)) ρ),1≤F i x)
    (small:∀i∈I,(∫x in twoChart (a i) (a i+s i • (e i:H)) (2*(ρ*L)),‖fderiv ℝ (F i) x‖^2 ∂μ)≤Λ*(∫p in m i,g p ∂ξ))
    (large:∀i∈I,(∫x in twoChart (a i) (a i+s i • (e i:H)) (2*R),‖fderiv ℝ (F i) x‖^2 ∂μ)≤Λ*(∫p,g p ∂ξ))
    (poin:∀i∈I,(∫x in twoChart (a i) (a i+s i • (e i:H)) (2*R),(F i x)^2 ∂μ)≤P*(∫p,g p ∂ξ)):
    (ρ^β*((β:ℝ)*μ.toSphere.real univ)*(1-ε))*
      (∑i∈I,(1+twoBallGain (Module.finrank ℝ H)*min (s i/ρ) 1)) ≤
      (Λ+(I.card:ℝ)*((16*50^β/(ε*L^β))*Λ+
        ((4*2^(β+2)*(β:ℝ)*50^β*ρ^β)/(ε*R^(β+2)))*P))*(∫p,g p ∂ξ) :=by
  classical
  let c:=(16:ℝ)*50^β/(ε*L^β)
  let d:=(4*2^(β+2)*(β:ℝ)*50^β*ρ^β)/(ε*R^(β+2))
  let C:=ρ^β*((β:ℝ)*μ.toSphere.real univ)*(1-ε)
  let A:=fun i=>1+twoBallGain (Module.finrank ℝ H)*min (s i/ρ) 1
  let E:=∫p,g p ∂ξ
  have lp:0<L:=by linarith
  have Rp:0<R:=(show 0<2*(ρ*L) by positivity).trans_le outer
  have c0:0≤c:=by dsimp only [c];positivity
  have d0:0≤d:=by dsimp only [d];positivity
  have localCost (i:ι) (hi:i∈I):C*A i ≤ Λ*(∫p in m i,g p ∂ξ)+(c*Λ+d*P)*E :=by
    have q:=actual_two_collar_local_cost μ β bp dim (F i) (sm i hi) (a i) (e i) (sp i hi)
      rp l50 ep e1 outer (dom i hi)
    have h:=q.trans (add_le_add (add_le_add (small i hi) (mul_le_mul_of_nonneg_left (large i hi) c0))
      (mul_le_mul_of_nonneg_left (poin i hi) d0))
    convert h using 1 <;> dsimp only [C,A,E] <;> ring
  have tot:=Finset.sum_le_sum localCost
  have rhs:(∑i∈I,(Λ*(∫p in m i,g p ∂ξ)+(c*Λ+d*P)*E))=
      Λ*(∫p in ⋃i∈I,m i,g p ∂ξ)+(I.card:ℝ)*((c*Λ+d*P)*E):=by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      ←integral_biUnion_finset (μ:=ξ) I ms dis (fun _ _=>gi.integrableOn)]
  rw [←Finset.mul_sum I A C,rhs] at tot
  have glob:(∫p in ⋃i∈I,m i,g p ∂ξ)≤E:=setIntegral_le_integral gi (Filter.Eventually.of_forall g0)
  have last:=tot.trans (add_le_add (mul_le_mul_of_nonneg_left glob Λ0) le_rfl)
  exact last.trans_eq (by ring)

#print axioms actual_charted_capacity_floor
end KiwiLean.S0003
