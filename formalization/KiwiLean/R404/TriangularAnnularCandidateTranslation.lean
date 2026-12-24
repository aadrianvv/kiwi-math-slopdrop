import KiwiLean.R404.TriangularAnnularCandidate
import KiwiLean.R404.TriangularArmTranslation
import Mathlib.Topology.Algebra.Group.Basic

/-! Translate cycles, their exact polygonal traces, and their bounded
path-component interiors; annular admissibility is preserved. -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical

namespace KiwiLean.R404.Triangular

theorem sitePoint_add (z x : Site) : sitePoint (z+x) = sitePoint z + sitePoint x := by
  apply Prod.ext <;> simp [sitePoint]

theorem edgePoint_add_left (z x y : Site) (t : ℝ) :
    edgePoint (z+x) (z+y) t = sitePoint z + edgePoint x y t := by
  apply Prod.ext <;> simp only [edgePoint,sitePoint,Prod.fst_add,Prod.snd_add,Int.cast_add] <;> ring

namespace LatticeCycle
variable (C : LatticeCycle)

def translate (z : Site) : LatticeCycle where
  order := C.order
  vertex := fun j => z+C.vertex j
  closes := by rw [C.closes]
  simple := fun _ _ h => C.simple (add_left_cancel h)
  edge := fun i => (adjacent_add_left_iff z _ _).mpr (C.edge i)

theorem translate_vertices (z : Site) :
    (C.translate z).vertices = (fun x => z+x) '' C.vertices := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨C.vertex i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨y,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

theorem translate_trace (z : Site) :
    (C.translate z).trace = (Homeomorph.addLeft (sitePoint z)) '' C.trace := by
  ext y
  constructor
  · intro hy
    obtain ⟨e,he⟩ := mem_iUnion.mp hy
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp e.property
    obtain ⟨t,ht,hy⟩ := he
    have H₁ : e.val.1 = z+C.vertex i.castSucc := (congrArg Prod.fst hi).symm
    have H₂ : e.val.2 = z+C.vertex i.succ := (congrArg Prod.snd hi).symm
    rw [H₁,H₂,edgePoint_add_left] at hy
    refine ⟨edgePoint (C.vertex i.castSucc) (C.vertex i.succ) t,?_,hy.symm⟩
    exact mem_iUnion.mpr ⟨⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,t,ht,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp e.property
    obtain ⟨t,ht,hx⟩ := he
    have H₁ : e.val.1 = C.vertex i.castSucc := (congrArg Prod.fst hi).symm
    have H₂ : e.val.2 = C.vertex i.succ := (congrArg Prod.snd hi).symm
    rw [H₁,H₂] at hx
    apply mem_iUnion.mpr
    refine ⟨⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,t,ht,?_⟩
    change sitePoint z+x = edgePoint (z+C.vertex i.castSucc) (z+C.vertex i.succ) t
    rw [edgePoint_add_left,hx]

theorem translate_inside_iff (z center x : Site) :
    z+x ∈ (C.translate z).inside (z+center) ↔ x ∈ C.inside center := by
  let e := Homeomorph.addLeft (sitePoint z)
  have he : (C.translate z).traceᶜ = e '' C.traceᶜ := by
    rw [C.translate_trace z, Set.image_compl_eq e.bijective]
  change JoinedIn (C.translate z).traceᶜ (sitePoint (z+center)) (sitePoint (z+x)) ↔ _
  rw [he,sitePoint_add,sitePoint_add]
  change JoinedIn (e '' C.traceᶜ) (e (sitePoint center)) (e (sitePoint x)) ↔
    JoinedIn C.traceᶜ (sitePoint center) (sitePoint x)
  constructor
  · intro h
    simpa [Set.image_image,Function.comp_def] using h.map e.symm.continuous.continuousOn
  · exact fun h => h.map e.continuous.continuousOn

end LatticeCycle

namespace AnnularCandidate
variable {l : ℕ} {center : Site} (C : AnnularCandidate center l)

def translate (z : Site) : AnnularCandidate (z+center) l := by
  refine ⟨C.val.translate z,⟨?_,?_⟩,?_⟩
  · rw [C.val.translate_vertices]
    rintro ⟨a,ha,he⟩
    exact C.property.1.1 ((add_left_cancel he) ▸ ha)
  · refine ⟨l,?_⟩
    intro x hx
    have E : z+(x-z) = x := by abel
    rw [← E] at hx ⊢
    change latticeDist (z+center) (z+(x-z)) ≤ l
    rw [latticeDist_add_left]
    exact C.inside_subset_box ((C.val.translate_inside_iff z center (x-z)).mp hx)
  · intro x hx
    rw [C.val.translate_vertices] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change l/2 ≤ latticeDist (z+center) (z+y) ∧ latticeDist (z+center) (z+y) ≤ l
    rw [latticeDist_add_left]
    exact C.property.2 y hy

#print axioms translate
end AnnularCandidate
end KiwiLean.R404.Triangular
