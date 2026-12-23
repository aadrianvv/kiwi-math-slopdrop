import KiwiLean.R404.Dec23RawReferenceRectangles
import KiwiLean.R404.Dec23FourBoxWindowExtension
import KiwiLean.R404.TriangularReferenceTails

/-! Untangle the ordinary arm part from the genuine off-critical
exponential rectangle test. At referenceRadius the bias budget is
exactly one. For bounded (i.e. not near-critical) reference radii
the arm bound is trivial, with one constant. At the critical point the
same constant controls every integer radius by going to a larger R.
This also supplies the finite outer-arm input for all compact-path
convergence, without a second copy of the off-critical hypotheses. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

/-- The same exponents and constants serve all p and all spatial paths,
not only a single first-order near-critical parameter. -/
theorem outside_suppliers_of_four_and_crossings {c η K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow 1 K) (tails:OffCriticalCrossingDecay):
    ReferenceRectangleInputs ∧ ∃A B h:ℝ,0≤A ∧ 0≤B ∧ 0<h ∧ ∀p:Icc (0:ℝ) 1,FiniteRadiusPowerInputs p A B h:=by
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_uniform_four_boxes hc hη disk (show (0:ℝ)≤1 by norm_num) K1 (show (0:ℝ)<1 by norm_num) raw
  obtain ⟨A,A0,arms⟩:=G.all_reference_arms
  obtain ⟨B,h,B0,hp,decay⟩:=tails
  have ref (p:Icc (0:ℝ) 1) (pc:(p:ℝ)≠1/2):
      SubcriticalTailInputs p (referenceRadius p) A B h ∨ SupercriticalTailInputs p (referenceRadius p) A B h:=by
    rcases decay p pc with left|right
    · exact Or.inl ⟨fun L pos bound=>arms p L pos (Or.inr bound),left⟩
    exact Or.inr ⟨fun L pos bound=>arms p L pos (Or.inr bound),right⟩
  refine ⟨⟨A,B,h,A0,B0,hp,ref⟩,A,B,h,A0,B0,hp,?_⟩
  intro p
  by_cases pc:(p:ℝ)=1/2
  · exact Or.inl (fun L pos=>arms p L pos (Or.inl pc))
  exact Or.inr ⟨referenceRadius p,referenceRadius_ge_one p pc,ref p pc⟩

#print axioms JointFisherGeometry.all_reference_arms
#print axioms outside_suppliers_of_four_and_crossings
end KiwiLean.R404.Triangular
