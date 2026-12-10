import KiwiLean.Nill.Wave1_1FacetSeparation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

open Set
namespace KiwiLean.Wave1_1

/-- A point outside the full-dimensional convex hull of finitely many
points strictly violates a halfspace whose intersection with the hull
is a facet. -/
theorem outside_point_violates_facet {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] [Nonempty I] (v : I → E) {p : E}
    (hp : p ∉ convexHull ℝ (range v))
    (hspan : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤) :
    ∃ (f : StrongDual ℝ E) (c : ℝ), (∀ x ∈ convexHull ℝ (range v), f x ≤ c) ∧
      c < f p ∧ (convexHull ℝ (range v) ∩ {x | f x = c}).Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (range v) ∩ {x | f x = c})) + 1 =
        Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (range v))) := by
  classical
  let P := convexHull ℝ (range v)
  let D := Module.finrank ℝ (vectorSpan ℝ P)
  have hc : IsCompact P := (finite_range v).isCompact_convexHull ℝ
  obtain ⟨f,c,hf,hcsep⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range v)) hc.isClosed hp
  have hn : P.Nonempty := (range_nonempty v).mono (subset_convexHull ℝ _)
  obtain ⟨a,ha,ham⟩ := hc.exists_isMaxOn hn f.continuous.continuousOn
  let W (n : ℕ) : Prop := ∃ (g : StrongDual ℝ E) (a : E), a ∈ P ∧
    (∀ y ∈ P, g y ≤ g a) ∧ g a < g p ∧
    Module.finrank ℝ (vectorSpan ℝ (g.toExposed P)) = n
  have rank_le (g : StrongDual ℝ E) : Module.finrank ℝ (vectorSpan ℝ (g.toExposed P)) ≤ D :=
    Submodule.finrank_mono (vectorSpan_mono ℝ (ContinuousLinearMap.toExposed.isExposed (l := g) (A := P)).subset)
  have hstart : W (Module.finrank ℝ (vectorSpan ℝ (f.toExposed P))) :=
    ⟨f,a,ha,fun x hx => ham hx,(hf a ha).trans hcsep,rfl⟩
  let N := Nat.findGreatest W D
  obtain ⟨g,z,hz,hgm,hsep,hN⟩ : W N := Nat.findGreatest_spec (rank_le f) hstart
  let F := g.toExposed P
  have hzF : z ∈ F := ⟨hz,hgm⟩
  have FF : IsExposed ℝ P F := ContinuousLinearMap.toExposed.isExposed
  have hFe : F = P ∩ {x | g x = g z} := by
    ext x
    change (x ∈ P ∧ ∀ y ∈ P, g y ≤ g x) ↔ x ∈ P ∧ g x = g z
    exact ⟨fun ⟨hx,H⟩ => ⟨hx,(hgm x hx).antisymm (H _ hz)⟩,
      fun ⟨hx,H⟩ => ⟨hx,fun y hy => (hgm y hy).trans_eq H.symm⟩⟩
  have hneq : F ≠ P := by
    intro hh
    have hk : vectorSpan ℝ P ≤ g.toLinearMap.ker := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hz]
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      have h1 : y ∈ F := hh ▸ hy
      rw [hFe] at h1
      change g (y-z) = 0
      rw [map_sub,show g y = g z from h1.2,sub_self]
    have H : g (p-z) = 0 := hk (hspan ▸ Submodule.mem_top)
    rw [map_sub,sub_eq_zero] at H
    exact hsep.ne H.symm
  have hlt : N < D := by
    rw [← hN]
    exact exposed_face_dimension_lt FF ⟨z,hzF⟩ hneq
  have hr : N + 1 = D := by
    apply (Nat.succ_le_of_lt hlt).antisymm
    by_contra! hh
    have hgap : Module.finrank ℝ (vectorSpan ℝ F) + 1 < D := by rw [hN]; exact hh
    obtain ⟨c,H,hH,hFH,_,hcs⟩ :=
      rotate_support_keep_separation v g hzF hgm hFe (hspan ▸ Submodule.mem_top) hsep hgap
    have hzg : z ∈ c.toExposed P := hH ▸ (Set.ssubset_iff_subset_ne.mp hFH).1 hzF
    have hW : W (Module.finrank ℝ (vectorSpan ℝ (c.toExposed P))) :=
      ⟨c,z,hz,hzg.2,hcs,rfl⟩
    have hLe := Nat.le_findGreatest (rank_le c) hW
    have hlt' : N < Module.finrank ℝ (vectorSpan ℝ H) := by
      rw [← hN]
      apply Submodule.finrank_lt_finrank_of_lt
      have hh' := hFH
      have hHs : IsExposed ℝ H F := FF.mono
        (hH ▸ (ContinuousLinearMap.toExposed.isExposed (l := c) (A := P)).subset)
        (Set.ssubset_iff_subset_ne.mp hh').1
      have hHlt := exposed_face_dimension_lt hHs ⟨z,hzF⟩ (Set.ssubset_iff_subset_ne.mp hh').2
      exact lt_of_le_of_ne (vectorSpan_mono ℝ (Set.ssubset_iff_subset_ne.mp hh').1)
        (fun eq => by rw [eq] at hHlt; exact (lt_irrefl _) hHlt)
    rw [hH] at hlt'
    exact (not_lt_of_ge hLe) hlt'
  refine ⟨g,g z,hgm,hsep,⟨z,hFe ▸ hzF⟩,?_⟩
  rw [← hFe,hN]
  exact hr

#print axioms outside_point_violates_facet
end KiwiLean.Wave1_1
