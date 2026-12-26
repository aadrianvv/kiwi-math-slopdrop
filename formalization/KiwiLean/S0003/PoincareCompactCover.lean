import KiwiLean.S0003.PoincareChartNerve
import KiwiLean.S0003.PoincareAtlasGap
/-! Compactness turns genuinely local chart estimates with unrelated
chart radii, constants and centers into one positive global gap. A finite
atlas, uniform Jacobian ratio or overlap lower bound is not an input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped BigOperators
variable {X τ:Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [PreconnectedSpace X] [Nonempty X]

theorem compact_cover_true_gap (ν:Measure X) [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    (vp:0<ν.real univ) (F:τ→X→ℝ) (E:τ→ℝ) (e0:∀u,0≤E u)
    (fi:∀u,Integrable (F u) ν) (f2:∀u,Integrable (fun x=>(F u x)^2) ν)
    (O U:X→Set X) (op:∀x,IsOpen (O x)) (own:∀x,x∈O x)
    (meas:∀x,MeasurableSet (U x)) (sub:∀x,O x⊆U x)
    (leaf:∀x,∃P:ℝ,0≤P ∧ ∀u,∃c:ℝ,(∫y in U x,(F u y-c)^2 ∂ν)≤P*(E u)):
    ∃C:ℝ,0<C ∧ ∀u,(∫x,(F u x-(∫z,F u z ∂ν)/ν.real univ)^2 ∂ν)≤C*(E u) :=by
  classical
  obtain ⟨S,cover⟩:=isCompact_univ.elim_finite_subcover O op
    (fun x _=>mem_iUnion.mpr ⟨x,own x⟩)
  have covers (x:X):∃i:S,x∈O i.val:=by
    obtain ⟨z,hz,hx⟩:=mem_iUnion₂.mp (cover (mem_univ x))
    exact ⟨⟨z,hz⟩,hx⟩
  let root:S:=Classical.choose (covers (Classical.choice ‹Nonempty X›))
  let : Nonempty S:=⟨root⟩
  choose P pos one using leaf
  let Pmax:ℝ:=∑i:S,P i.val
  have P0:0≤Pmax:=Finset.sum_nonneg fun i _=>pos i.val
  have Ple (i:S):P i.val≤Pmax:=Finset.single_le_sum (f:=fun i:S=>P i.val) (fun j _=>pos j.val) (Finset.mem_univ _)
  let oo:=fun i:S=>O i.val
  let uu:=fun i:S=>U i.val
  have ooOpen:∀i,IsOpen (oo i):=fun i=>op i.val
  obtain ⟨m,mp,edge⟩:=finite_overlap_volume ν oo ooOpen
  let k:ℝ:=(Fintype.card S:ℝ)*(2*Pmax+2*ν.real univ*(Fintype.card S:ℝ)^2*(4*Pmax/m))
  have k0:0≤k:=by dsimp only [k];positivity
  refine ⟨k+1,by linarith,?_⟩
  intro u
  choose c cc using (fun i:S=>one i.val u)
  have allU (x:X):∃i:S,x∈uu i:=by obtain ⟨i,hi⟩:=covers x; exact ⟨i,sub i.val hi⟩
  have dist (i:S):(chartNerve oo).Reachable i root:=chart_nerve_connected oo ooOpen
    (fun j=>⟨j.val,own j.val⟩) covers i root
  have main:=finite_chart_poincare ν vp uu (fun i=>meas i.val) allU (chartNerve oo) root dist mp P0 (e0 u)
    (fun i j adj=>(edge i j adj).trans (measureReal_mono (inter_subset_inter (sub i.val) (sub j.val))))
    (F u) (fi u) (f2 u) c (fun i=>(cc i).trans (mul_le_mul_of_nonneg_right (Ple i) (e0 u)))
  exact main.trans (mul_le_mul_of_nonneg_right (by linarith : k≤k+1) (e0 u))

#print axioms compact_cover_true_gap
end KiwiLean.S0003
