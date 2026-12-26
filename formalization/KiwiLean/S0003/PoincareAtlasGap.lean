import KiwiLean.S0003.PoincareChartOverlap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
/-! Genuine finite-chart propagation of the Poincaré gap at the total
mean, with an explicit constant.  The chart centers may depend on the
particular function, but the energy constant never does. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set SimpleGraph
open scoped BigOperators
variable {X ι:Type*} [MeasurableSpace X] [Fintype ι]

theorem finite_chart_poincare (ν:Measure X) [IsFiniteMeasure ν] (vp:0<ν.real univ)
    (U:ι→Set X) (um:∀i,MeasurableSet (U i)) (cover:∀x,∃i,x∈U i)
    (G:SimpleGraph ι) (root:ι) (reach:∀i,G.Reachable i root)
    {m P E:ℝ} (mp:0<m) (P0:0≤P) (E0:0≤E)
    (overlapMass:∀i j,G.Adj i j→m≤ν.real (U i∩U j))
    (F:X→ℝ) (iF:Integrable F ν) (iF2:Integrable (fun x=>(F x)^2) ν)
    (c:ι→ℝ) (localCost:∀i,(∫x in U i,(F x-c i)^2 ∂ν)≤P*E) :
    (∫x,(F x-(∫z,F z ∂ν)/ν.real univ)^2 ∂ν)≤
      ((Fintype.card ι:ℝ)*(2*P+2*ν.real univ*(Fintype.card ι:ℝ)^2*(4*P/m)))*E :=by
  classical
  let n:ℝ:=Fintype.card ι
  let v:=(4*P/m)*E
  have v0:0≤v:=by unfold v;positivity
  have ed (i j:ι) (ij:G.Adj i j):(c i-c j)^2≤v:=by
    have r:=(mul_le_mul_of_nonneg_right (overlapMass i j ij) (sq_nonneg _)).trans
      ((overlap_chart_shift ν F iF iF2 (U i) (U j) (c i) (c j)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (localCost i) (localCost j)) zero_le_two))
    apply (le_of_mul_le_mul_left _ mp)
    exact r.trans_eq (by unfold v;field_simp;ring)
  let d:=fun x=>(F x-c root)^2
  have di:Integrable d ν:=integrable_deviation ν F iF iF2 (c root)
  let K:=2*(P*E+ν.real univ*(n^2*v))
  have one (i:ι):(∫x in U i,d x ∂ν)≤K:=by
    have delta:=(connected_chart_shift G c v0 ed (reach i))
    have Ii:IntegrableOn (fun x=>(F x-c i)^2) (U i) ν:=(integrable_deviation ν F iF iF2 _).integrableOn
    let b:=(c i-c root)^2
    have ib:IntegrableOn (fun _:X=>b) (U i) ν:=integrableOn_const
    have z (x:X):d x≤2*((F x-c i)^2+b):=by
      unfold d b;nlinarith only [sq_nonneg (F x-2*c i+c root)]
    have q:=integral_mono di.integrableOn ((Ii.add ib).const_mul 2) z
    change (∫x in U i,d x ∂ν)≤∫x in U i,2*((F x-c i)^2+b) ∂ν at q
    rw [integral_const_mul,integral_add Ii ib,setIntegral_const,smul_eq_mul] at q
    have l:ν.real (U i)*b≤ν.real univ*(n^2*v):=
      mul_le_mul (measureReal_mono (subset_univ _)) delta (sq_nonneg _) measureReal_nonneg
    exact q.trans (mul_le_mul_of_nonneg_left (add_le_add (localCost i) l) zero_le_two)
  let f:=fun i:ι=>(U i).indicator d
  have fi (i:ι):Integrable (f i) ν:=di.indicator (um i)
  have f0 (i:ι) (x:X):0≤f i x:=by by_cases h:x∈U i <;> simp [f,h,d,sq_nonneg]
  have dom (x:X):d x≤∑i:ι,f i x:=by
    obtain ⟨i,hi⟩:=cover x
    have a:=Finset.single_le_sum (f:=fun i=>f i x) (fun j _=>f0 j x) (Finset.mem_univ i)
    simpa only [f,indicator_of_mem hi] using a
  have sum:=integral_mono di (integrable_finsetSum _ (fun i _=>fi i)) dom
  rw [integral_finsetSum _ (fun i _=>fi i)] at sum
  have k (i:ι): (∫x,f i x ∂ν)≤K:=by unfold f;rw [integral_indicator (um i)];exact one i
  have w:=sum.trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>k i))
  have mn:=actual_mean_minimizes ν F iF iF2 vp (c root)
  refine mn.trans (w.trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp only [n,v,K];ring

#print axioms finite_chart_poincare
end KiwiLean.S0003
