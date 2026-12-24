import KiwiLean.R404.Dec24SchoenfliesArcCore
import KiwiLean.R404.TriangularSingleContactNesting
import Schoenflies.Graph.Drawing
import Schoenflies.Polygonal

/-! Native drawing of the literal induced triangular graph, using one
orientation per unordered edge. This is a geometric adapter toward the
finite biconnected outer-face theorem; it does not assert that theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Graph
open scoped Classical
abbrev DPlane := Schoenflies.Plane
abbrev Edge := Site × Site

def chart : DPlane ≃ₜ Plane := GPSArc.schoenfliesCartesianChart 0
def point (x : Site) : DPlane := chart.symm (sitePoint x)
def preferred (x y : Site) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)
theorem preferred_asymm {x y : Site} (h : preferred x y) : ¬ preferred y x := by
  rcases h with h | ⟨h,h'⟩ <;> rintro (g|⟨g,g'⟩) <;> omega

theorem preferred_total {x y : Site} (h : x ≠ y) : preferred x y ∨ preferred y x := by
  by_cases a : x.1 = y.1
  · have b : x.2 ≠ y.2 := fun z => h (Prod.ext a z)
    rcases lt_or_gt_of_ne b with z|z
    · exact Or.inl (Or.inr ⟨a,z⟩)
    · exact Or.inr (Or.inr ⟨a.symm,z⟩)
  · rcases lt_or_gt_of_ne a with z|z
    · exact Or.inl (Or.inl z)
    · exact Or.inr (Or.inl z)

def valid (V : Set Site) (e : Edge) : Prop :=
  e.1 ∈ V ∧ e.2 ∈ V ∧ adjacent e.1 e.2 ∧ preferred e.1 e.2

def induced (W : Set Site) : Graph DPlane Edge where
  vertexSet := point '' W
  IsLink e u v := valid W e ∧ ((u=point e.1 ∧ v=point e.2) ∨ (u=point e.2 ∧ v=point e.1))
  isLink_symm := by
    intro e _
    constructor
    intro u v h
    rcases h with ⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨h,Or.inr ⟨rfl,rfl⟩⟩
    · exact ⟨h,Or.inl ⟨rfl,rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e u v x y ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp
  left_mem_of_isLink := by
    rintro e u v ⟨hv,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact mem_image_of_mem point hv.1
    · exact mem_image_of_mem point hv.2.1

theorem point_injective : Injective point := chart.symm.injective.comp sitePoint_injective

theorem edge_mem_iff_valid {W : Set Site} {e : Edge} : e ∈ E(induced W) ↔ valid W e := by
  constructor
  · intro h
    obtain ⟨u,v,huv⟩ := (induced W).exists_isLink_of_mem_edgeSet h
    exact huv.1
  · intro h
    exact Graph.IsLink.edge_mem (G := induced W) (x := point e.1) (y := point e.2) (e := e) ⟨h,Or.inl ⟨rfl,rfl⟩⟩

def draw (e : Edge) (t : ℝ) : DPlane := chart.symm (edgePoint e.1 e.2 t)

theorem edgeArc_eq (e : Edge) : Graph.edgeArc draw e = chart.symm '' edgeImage e.1 e.2 := by
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨edgePoint e.1 e.2 t,⟨t,ht,rfl⟩,rfl⟩
  · rintro ⟨p,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,rfl⟩

theorem distinct_pairs_intersection {W : Set Site} {e f : Edge} (he : valid W e) (hf : valid W f)
    (hne : e ≠ f) {p : Plane} (hp : p ∈ edgeImage e.1 e.2) (hp' : p ∈ edgeImage f.1 f.2) :
    ∃ z ∈ ({e.1,e.2} : Set Site) ∩ {f.1,f.2}, p = sitePoint z := by
  obtain ⟨z,hze,hzf⟩ := adjacent_edge_images_nonempty_implies_common_site he.2.2.1 hf.2.2.1 ⟨p,hp,hp'⟩
  obtain ⟨a,ha,hza,hadj,ae⟩ := edgeImage_with_common_source he.2.2.1 hze
  obtain ⟨b,hb,hzb,hbdj,be⟩ := edgeImage_with_common_source hf.2.2.1 hzf
  have pair {e : Edge} {z a : Site} (hz : z ∈ ({e.1,e.2} : Set Site))
      (ha : a ∈ ({e.1,e.2} : Set Site)) (hne : z ≠ a) :
      (e.1=z ∧ e.2=a) ∨ (e.1=a ∧ e.2=z) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz ha
    rcases hz with hz|hz <;> rcases ha with ha|ha
    · exact (hne (hz.trans ha.symm)).elim
    · exact Or.inl ⟨hz.symm,ha.symm⟩
    · exact Or.inr ⟨ha.symm,hz.symm⟩
    · exact (hne (hz.trans ha.symm)).elim
  have hab : a ≠ b := by
    intro eq
    subst b
    rcases pair hze ha hza with ⟨e1,e2⟩|⟨e1,e2⟩ <;>
      rcases pair hzf hb hzb with ⟨f1,f2⟩|⟨f1,f2⟩
    · exact hne (Prod.ext (e1.trans f1.symm) (e2.trans f2.symm))
    · exact preferred_asymm (e1 ▸ e2 ▸ he.2.2.2) (f1 ▸ f2 ▸ hf.2.2.2)
    · exact preferred_asymm (e1 ▸ e2 ▸ he.2.2.2) (f1 ▸ f2 ▸ hf.2.2.2)
    · exact hne (Prod.ext (e1.trans f1.symm) (e2.trans f2.symm))
  have hh := edgeImage_common_source_inter_subset hadj hbdj hab
  exact ⟨z,⟨hze,hzf⟩,hh ⟨ae ▸ hp,be ▸ hp'⟩⟩

#print axioms edge_mem_iff_valid
#print axioms distinct_pairs_intersection
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
