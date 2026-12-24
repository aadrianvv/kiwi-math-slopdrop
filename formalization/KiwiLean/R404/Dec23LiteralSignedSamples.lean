import KiwiLean.R404.Dec23UnrestrictedMicroGeometry
import KiwiLean.R404.TriangularMultipointLimitInputs
import KiwiLean.R404.TriangularSpatialRounding
import KiwiLean.R404.Dec23BiasMeshProbability
import KiwiLean.R404.Dec23SignedMomentTransfer
/-! Genuine mesh-site sample of an unrestricted k-terminal physical path.
The lattice vertices are exactly those in the cell decomposition of the
ordinary signed volume moments; off-grid macroscopic rounding is paid. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function PlaneFusion
open scoped ENNReal NNReal Topology Classical

def physicalSampleMarks {m:ℕ}(y:Fin m→ℝ×ℝ)(j:Fin (m+1)):PhysicalPlane:=
  equilateralCoordinates (Fin.cons (α:=fun _:Fin (m+1)=>ℝ×ℝ) (0:ℝ×ℝ) y j)

def physicalSamplePath {m:ℕ}(y:Fin m→ℝ×ℝ)(lam:ℝ):NearCriticalMultipointPath (physicalSampleMarks y) 0 lam where
  p:=nearCriticalProbability lam
  points R:=Fin.cons (α:=fun _:Fin (m+1)=>Site) 0 (fun i=>latticeFloorSite R (y i))
  anchored _:=Fin.cons_zero _ _
  boundedRounding:=by
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp j
    refine Fin.cases ?_ (fun i=>?_) j
    · simpa only [physicalSampleMarks,Fin.cons_zero,latticeFloorSite_zero] using dist_scaledEquilateral_floor_le rp (0:ℝ×ℝ)
    · simpa only [physicalSampleMarks,Fin.cons_succ] using dist_scaledEquilateral_floor_le rp (y i)
  parameter:=fun _=>lam
  parameter_limit:=tendsto_const_nhds
  parameter_eq:=nearCriticalProbability_eventually_eq lam

theorem finite_mark_aperture {ι:Type*}[Finite ι][Nonempty ι]{z:ι→PhysicalPlane}(inj:Injective z):
    ∃r:ℝ,0<r ∧ Pairwise fun i j=>4*r<dist (z i) (z j):=by
  classical
  let d:=fun ij:ι×ι=>if ij.1=ij.2 then 1 else dist (z ij.1) (z ij.2)
  have dp (ij:ι×ι):0<d ij:=by
    dsimp only [d]
    split
    · norm_num
    · exact dist_pos.mpr (inj.ne (by assumption))
  obtain ⟨h,_,least⟩:=Set.exists_min_image (Set.univ:Set (ι×ι)) d Set.finite_univ Set.univ_nonempty
  refine ⟨d h/8,div_pos (dp h) (by norm_num),?_⟩
  intro i j ne
  have cmp:=least (i,j) (Set.mem_univ _)
  have eq:d (i,j)=dist (z i) (z j):=ite_eq_right ne
  rw [eq] at cmp
  linarith only [dp h,cmp]

theorem physical_samples_of_ordinary_paths {m:ℕ}(y:Fin m→ℝ×ℝ)
    (inj:Injective (Fin.cons (0:ℝ×ℝ) y))(lam:ℝ)
    (joint:∀r:ℝ,0<r→(Pairwise fun i j=>4*r<dist (physicalSampleMarks y i) (physicalSampleMarks y j))→
      ∃A:ℝ,Tendsto (fun R:ℝ=>R^(armExponent*(Fintype.card (Fin (m+1)):ℝ))*
        (siteLaw ((physicalSamplePath y lam).p R)).real (pointLinks ((physicalSamplePath y lam).points R) 0)) atTop (𝓝 A)):
    ∃A:ℝ,Tendsto (fun R:ℝ=>sampledTagMass (nearCriticalProbability lam R) R y) atTop (𝓝 A):=by
  have distinct:Injective (physicalSampleMarks y):=equilateralCoordinates_injective.comp inj
  obtain ⟨r,rp,sep⟩:=finite_mark_aperture distinct
  obtain ⟨A,H⟩:=joint r rp sep
  refine ⟨A,H.congr fun R=>?_⟩
  change R^(armExponent*(Fintype.card (Fin (m+1)):ℝ))*(siteLaw (nearCriticalProbability lam R)).real _=_
  rw [sampledTagMass,Fintype.card_fin]
  congr 2
  ext w
  exact forall_congr' (fun _=>mem_originCluster_iff_walk.symm)

#print axioms physical_samples_of_ordinary_paths
end KiwiLean.R404.Triangular.RecordCross
