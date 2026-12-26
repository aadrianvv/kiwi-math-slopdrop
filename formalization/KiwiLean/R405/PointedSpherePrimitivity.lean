import KiwiLean.R405.StageCoordinateTransport
import KiwiLean.R405.RationalDegreeNoninjective

/-! # Primitivity of the actual pointed-germ normalization
The physical projection of the normalization determines each point by its
whole neighborhood filter, not by a generic counting argument. Thus every
common continuous open right factor of its two coordinates is injective.
This applies over regular and singular chart points alike. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial
open scoped OnePoint
noncomputable section

/-- This is an equality, not merely convergence of the image germs. -/
theorem projection_reads_full_neighborhood {D Y:Type*} [TopologicalSpace D]
    [TopologicalSpace Y] [T2Space Y] (P:ℕ→D→Y) (hc:∀n,Continuous (P n))
    (op:∀n,IsOpenMap (stagePoint P n)) (x:StageSurface P) :
    Filter.map (surfaceValue P hc) (𝓝 x)=surfaceFilter P x := by
  induction x using Quotient.inductionOn' with | _ w =>
   obtain ⟨n,u⟩:=w
   change Filter.map (surfaceValue P hc) (𝓝 (stagePoint P n u))=surfaceFilter P (stagePoint P n u)
   rw [←(op n).map_nhds_eq ((AtlasCertificate.stagePoint_continuous P n).continuousAt (x:=u)),
     Filter.map_map,surfaceFilter_stage]
   rfl

theorem primitive_of_full_neighborhoods {D Y Z:Type*} [TopologicalSpace D]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] (P:ℕ→D→Y)
    (hc:∀n,Continuous (P n)) (op:∀n,IsOpenMap (stagePoint P n))
    (u:StageSurface P→Z) (cu:Continuous u) (ou:IsOpenMap u)
    (v:Z→Y) (factor:∀x,surfaceValue P hc x=v (u x)) : Injective u := by
  intro x y he
  apply surfaceFilter_injective P
  have E:surfaceValue P hc=v ∘ u:=funext factor
  rw [←projection_reads_full_neighborhood P hc op,←projection_reads_full_neighborhood P hc op,
    E,←Filter.map_map,←Filter.map_map,ou.map_nhds_eq (cu.continuousAt (x:=x)),
    ou.map_nhds_eq (cu.continuousAt (x:=y)),he]

/-- In *any* spherical coordinate of the true surface, a normalized rational
map of degree at least two cannot be a common right factor of both projected
functions. The openness of the rational factor is the ordinary open mapping
property; no Galois or function-field normalization hypothesis. -/
theorem pointed_sphere_no_common_cover {D Y₁ Y₂:Type*} [TopologicalSpace D]
    [TopologicalSpace Y₁] [T2Space Y₁] [TopologicalSpace Y₂] [T2Space Y₂]
    (P:ℕ→D→Y₁×Y₂) (hc:∀n,Continuous (P n)) (op:∀n,IsOpenMap (stagePoint P n))
    (e:StageSurface P≃ₜOnePoint ℂ) (n:ℕ) (A B:ℂ[X]) (hn:2≤n)
    (top:A.coeff n≠0 ∨ B.coeff n≠0) (nc:∀z:ℂ,A.eval z≠0 ∨ B.eval z≠0)
    (cr:Continuous (sphereRational n A B)) (or':IsOpenMap (sphereRational n A B))
    (v:OnePoint ℂ→Y₁) (w:OnePoint ℂ→Y₂)
    (first:∀x,(surfaceValue P hc x).1=v (sphereRational n A B (e x)))
    (second:∀x,(surfaceValue P hc x).2=w (sphereRational n A B (e x))) : False := by
  have h:=primitive_of_full_neighborhoods P hc op ((sphereRational n A B) ∘ e)
    (cr.comp e.continuous) (or'.comp e.isOpenMap) (fun z=>(v z,w z)) (fun x=>Prod.ext (first x) (second x))
  apply rational_degree_two_not_injective n A B hn top nc
  intro x y he
  have hx:(sphereRational n A B ∘ e) (e.symm x)=(sphereRational n A B ∘ e) (e.symm y):=by
    simp only [Function.comp_apply,e.apply_symm_apply,he]
  simpa only [e.apply_symm_apply] using congrArg e (h hx)

#print axioms projection_reads_full_neighborhood
#print axioms primitive_of_full_neighborhoods
#print axioms pointed_sphere_no_common_cover
end
end KiwiLean.R405
