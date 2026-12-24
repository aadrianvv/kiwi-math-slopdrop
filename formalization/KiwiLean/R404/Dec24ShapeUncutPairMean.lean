import KiwiLean.R404.Dec24ShapeUncutGraph
import KiwiLean.R404.Dec24ShapeCutoffDensity
import KiwiLean.R404.Dec24ShapeMarkedEnergyBudget
import KiwiLean.R404.Dec24ShapeActualCutoffMoments

/-! The **unconditioned** empirical local tuple polynomial has a Euclidean
step density even if the cluster is infinite. No finiteness of the entire
cluster, no no-arm event and no pointwise limiting density are used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ShapeMicroscopic
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology

def boxWeight {m:ℕ} (h:(Fin m→ℝ×ℝ)→ᵇℝ) (R:ℝ) (x:Fin m→Site) : ℝ :=
  (R^(-volumeExponent))^m*h (fun i=>R⁻¹ • latticeCoordinates (x i))

def boxRead {m:ℕ} (h:(Fin m→ℝ×ℝ)→ᵇℝ) (R K:ℝ) :=
  shapePoly (shapeTupleBox m R (euclideanCutoffBoxScale K)) (boxWeight h R)

private theorem sum_lattice_tuple_box {m:ℕ} (L:ℝ)(f:(Fin m→Site)→ℝ):
    (∑x : Fin m→latticeBox L,f (fun i=>(x i).val)) =
      ∑x∈Fintype.piFinset (fun _:Fin m=>(finite_latticeBox L).toFinset), f x:=by
  apply Finset.sum_bij (fun x _ i=>(x i).val)
  · intro x _; apply Fintype.mem_piFinset.mpr; intro i
    exact (finite_latticeBox L).mem_toFinset.mpr (x i).property
  · intro x _ y _ eqn
    exact funext (fun i=>Subtype.ext (congrFun eqn i))
  · intro x hx
    refine ⟨fun i=>⟨x i,(finite_latticeBox L).mem_toFinset.mp (Fintype.mem_piFinset.mp hx i)⟩,mem_univ _,rfl⟩
  · intro _ _;rfl

theorem boxRead_mean_eq {m:ℕ} (mp:0<m) (p:Set.Icc (0:ℝ) 1) {R:ℝ} (rp:0<R)
    (K:ℝ) (h:(Fin m→ℝ×ℝ)→ᵇℝ):
    R^armExponent*(∫ω,boxRead h R K ω ∂siteLaw p) =
      ∫ y,h (fun i=>roundedCoordinates R (y i))*boxOriginDensity p R K m y:=by
  let L:=euclideanCutoffBoxScale K*R
  let W (x:Fin m→Site):=h (fun i=>R⁻¹ • latticeCoordinates (x i))
  let prob (x:Fin m→Site):=(siteLaw p).real (jointOrigin x)
  let weight (x:Fin m→Site):=W x*(R^(armExponent*((m+1:ℕ):ℝ))*prob x)
  have hc : (∫y,h (fun i=>roundedCoordinates R (y i))*boxOriginDensity p R K m y)=
      (R⁻¹)^(2*m)*∑x : Fin m→latticeBox L, weight (fun i=>(x i).val):=by
    rw [←integral_latticeTupleStep_eq rp]
    apply integral_congr_ae
    filter_upwards with y
    rw [boxOriginDensity,latticeTupleStep_eq_floor rp,latticeTupleStep_eq_floor rp]
    change h (fun i=>roundedCoordinates R (y i))*(if H: ∀i,latticeFloorSite R (y i)∈latticeBox L then _ else _)=_
    split_ifs with H
    · simp only [weight,W,prob,jointOrigin_cons_zero_eq mp,roundedCoordinates]
    · exact mul_zero _
  rw [hc,sum_lattice_tuple_box]
  let I:=shapeTupleBox m R (euclideanCutoffBoxScale K)
  change R^armExponent*(∫ω,∑x∈I,(jointOrigin x).indicator (fun _=>boxWeight h R x) ω ∂siteLaw p)=
    (R⁻¹)^(2*m)*∑x∈I,weight x
  rw [integral_finsetSum _ (fun x _=>(integrable_const _).indicator (measurableSet_jointOrigin x)),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_indicator_const _ (measurableSet_jointOrigin x),smul_eq_mul]
  change R^armExponent * (prob x*((R^(-volumeExponent))^m*W x)) =
    (R⁻¹)^(2*m)*(W x*(R^(armExponent*((m+1:ℕ):ℝ))*prob x))
  rw [show (R⁻¹)^(2*m)*(W x*(R^(armExponent*((m+1:ℕ):ℝ))*prob x))=
    ((R⁻¹)^(2*m)*R^(armExponent*((m+1:ℕ):ℝ)))*(W x*prob x) by ring,marked_cell_scale rp]
  ring

#print axioms boxRead_mean_eq
end KiwiLean.R404.Triangular.ShapeMicroscopic
end
