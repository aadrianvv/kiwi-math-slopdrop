import KiwiLean.R398.PeelSquareTrace

/-!
# Disjoint physical paths give disjoint traces in the closed disk

For ordinary site walks, use open regions separately for each
color and cap both walks at their exposed midpoints. Although
opposite tiles touch, the two open traces cannot touch, and each
cap has exactly one incident site inside the domain.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section
open Banks

variable {V A B : Set Site}

def TracePair (a b c d : ℂ) : Prop :=
  ∃ w f : ℝ → ℂ, Continuous w ∧ Continuous f ∧ (∀ t, ‖w t‖≤1) ∧ (∀ t, ‖f t‖≤1) ∧
    w 0 = a ∧ w 1 = b ∧ f 0 = c ∧ f 1 = d ∧ ∀ t s, w t ≠ f s

theorem chart_trace (D : Pointed V) {S T : Set ℂ} {a b c d : ℂ}
    (sa : S ⊆ closure (tileRegion V)) (ta : T ⊆ closure (tileRegion V))
    (off : Disjoint S T) (p : JoinedIn S a b) (q : JoinedIn T c d) :
    TracePair (D.relative a) (D.relative b) (D.relative c) (D.relative d) := by
  have bound {x : ℂ} (h : x ∈ closure (tileRegion V)) : ‖D.relative x‖ ≤ 1 := by
    rw [D.relative_size,← dist_zero_right,← mem_closedBall]
    exact D.toDiskMap.project_closure h
  refine ⟨fun s => D.relative (p.somePath.extend s),fun t => D.relative (q.somePath.extend t),
    D.relative_cont.comp_continuous p.somePath.continuous_extend (fun s => sa (in_path p s)),
    D.relative_cont.comp_continuous q.somePath.continuous_extend (fun t => ta (in_path q t)),
    fun s => bound (sa (in_path p s)),fun t => bound (ta (in_path q t)),?_,?_,?_,?_,?_⟩
  · exact congrArg D.relative p.somePath.extend_zero
  · exact congrArg D.relative p.somePath.extend_one
  · exact congrArg D.relative q.somePath.extend_zero
  · exact congrArg D.relative q.somePath.extend_one
  intro s t eq
  have same := D.relative_inj (sa (in_path p s)) (ta (in_path q t)) eq
  exact Set.disjoint_left.mp off (in_path p s) (same.symm ▸ in_path q t)

variable {a a' b b' c c' d d' : Site}

theorem capped_union (e : adjacent a a') (f : adjacent b b') (w : Walk A a b) :
    capped A (middle a a') (middle b b') ⊆ unionTiles A := by
  rintro z (inside|ends)
  · exact interior_subset inside
  rcases ends with rfl|eq
  · exact mem_union.mpr ⟨_,w.1,middle_tile e⟩
  rw [mem_singleton_iff.mp eq]
  exact mem_union.mpr ⟨_,w.target_mem,middle_tile f⟩

theorem capped_disjoint (sa : A ⊆ V) (off : Disjoint A B)
    (l : Exposed V a a') (r : Exposed V b b')
    (s : Exposed V c c') (t : Exposed V d d') (p : Walk A a b) (q : Walk B c d) :
    Disjoint (capped A (middle a a') (middle b b')) (capped B (middle c c') (middle d d')) := by
  apply Set.disjoint_left.mpr
  intro z hz hq
  obtain ⟨x,hx,zx⟩ := mem_union.mp (capped_union l.adj r.adj p hz)
  have nx : x ∉ B := Set.disjoint_left.mp off hx
  rcases hq with inside|ends
  · exact tile_outside nx zx inside
  rcases ends with rfl|eq
  · rcases middle_only s.adj zx with rfl|rfl
    · exact nx q.1
    exact s.outside (sa hx)
  rw [mem_singleton_iff.mp eq] at zx
  rcases middle_only t.adj zx with rfl|rfl
  · exact nx q.target_mem
  exact t.outside (sa hx)

theorem site_trace_disjoint (D : Pointed V) (sa : A ⊆ V) (sb : B ⊆ V) (off : Disjoint A B)
    (l : Exposed V a a') (r : Exposed V b b')
    (s : Exposed V c c') (t : Exposed V d d') (p : Walk A a b) (q : Walk B c d) :
    TracePair (D.relative (middle a a')) (D.relative (middle b b'))
      (D.relative (middle c c')) (D.relative (middle d d')) := by
  apply chart_trace D _ _ (capped_disjoint sa off l r s t p q)
    (join_boundary l.adj r.adj p).symm (join_boundary s.adj t.adj q).symm
  · exact (capped_union l.adj r.adj p).trans (by
      rw [← closure_tiles];exact closure_mono (tileRegion_mono sa))
  · exact (capped_union s.adj t.adj q).trans (by
      rw [← closure_tiles];exact closure_mono (tileRegion_mono sb))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
