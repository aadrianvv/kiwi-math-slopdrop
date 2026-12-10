import KiwiLean.Wave3_7RationalGraft

/-! Simultaneous disjoint grafts in one fixed host. Local hypotheses are required
once in the reference host. The induction proves that each untouched corner,
and hence both its integral interfaces, persists through all earlier grafts. -/
namespace KiwiLean.Wave3_7
open Set Polynomial
noncomputable section
variable {J : Type*} [Fintype J]

structure GraftSite (P₀ : Set (J → ℝ)) where
  h : (J → ℝ) →ₗ[ℝ] ℝ
  R : Set (J → ℝ)
  a : ℝ
  b : ℝ
  ordered : a<b
  convex_nonbase : Convex ℝ R
  cap_nonempty : (graftCap h R a).Nonempty
  cap_inside : graftCap h R a ⊆ P₀
  retained_inside : graftHost h P₀ b ⊆ R
  rational_cap : IsRationalPolytope (graftCap h R a)
  integral_base : IsIntegralPolytope (graftBase h R a)
  integral_corner : IsIntegralPolytope (graftCorner h P₀ b)
  integral_section : IsIntegralPolytope (graftSection h P₀ b)

variable {P₀ : Set (J → ℝ)}
def GraftSite.capCount (s : GraftSite P₀) (k : ℕ) : ℚ :=
  (dilatedLattice k (graftCap s.h s.R s.a)).ncard

/-- Iterate the actual convex hull construction, independently of any count. -/
def graftFamily : List (GraftSite P₀) → Set (J → ℝ) → Set (J → ℝ)
  | [], P => P
  | s::L, P => graftFamily L (graft s.h P s.R s.a s.b)

/-- Starting at a rational convex subpolytope (which may already have the
penultimate cuts), a finite family of disjoint local modifications contributes
exactly its list of cap counts plus an ordinary polynomial. -/
theorem graft_family_count (h₀ : IsIntegralPolytope P₀)
    (L : List (GraftSite P₀))
    (disj : L.Pairwise fun s t => Disjoint (graftCorner s.h P₀ s.b) (graftCorner t.h P₀ t.b))
    (P : Set (J → ℝ)) (hP : Convex ℝ P) (hPr : IsRationalPolytope P) (hsub : P⊆P₀)
    (local_eq : ∀ s ∈ L, graftCorner s.h P s.b = graftCorner s.h P₀ s.b)
    (x₀ : J → ℝ) (hx : x₀ ∈ P) (habove : ∀ s ∈ L, s.b ≤ s.h x₀) :
    let K := graftFamily L P
    Convex ℝ K ∧ IsRationalPolytope K ∧ K ⊆ P ∧
      ∃ B : ℚ[X], ∀ k : ℕ, 0<k →
        ((dilatedLattice k K).ncard:ℚ) = (dilatedLattice k P).ncard +
          (L.map fun s => s.capCount k).sum+B.eval (k:ℚ) := by
  induction L generalizing P with
  | nil => exact ⟨hP,hPr,Subset.rfl,0,by simp [graftFamily]⟩
  | cons s L ih =>
    obtain ⟨hd,hrest⟩ := List.pairwise_cons.mp disj
    let K := graft s.h P s.R s.a s.b
    have hc := local_eq s (by simp)
    have cap_in : graftCap s.h s.R s.a ⊆ P := by
      intro x hx'
      have h : x ∈ graftCorner s.h P₀ s.b := ⟨s.cap_inside hx',hx'.2.trans s.ordered.le⟩
      exact (hc.symm ▸ h : x ∈ graftCorner s.h P s.b).1
    have sk : K⊆P := graft_subset_host hP cap_in
    have keep {x} (hp : x∈P) (hab : s.b≤s.h x) : x∈K :=
      subset_convexHull ℝ _ (Or.inr (show x ∈ graftHost s.h P s.b from ⟨hp,hab⟩))
    have section_eq : graftSection s.h P s.b = graftSection s.h P₀ s.b := by
      ext x
      refine ⟨fun h => ⟨hsub h.1,h.2⟩,fun h => ?_⟩
      have hmem : x∈graftCorner s.h P₀ s.b := ⟨h.1,h.2.le⟩
      exact ⟨(hc.symm ▸ hmem : x ∈ graftCorner s.h P s.b).1,h.2⟩
    have hsec : IsIntegralPolytope (graftSection s.h P s.b) := section_eq ▸ s.integral_section
    have has := habove s (by simp)
    obtain ⟨B,hB⟩ := graft_polynomial_correction hP s.convex_nonbase cap_in
      (fun x hx' => s.retained_inside ⟨hsub hx'.1,hx'.2⟩) s.cap_nonempty
      ⟨x₀,hx,has⟩ s.ordered h₀ hsub (hc ▸ s.integral_corner) s.integral_base hsec
    have touch (t : GraftSite P₀) (ht : t∈L) :
        graftCorner t.h K t.b = graftCorner t.h P₀ t.b := by
      ext x
      refine ⟨fun h => ⟨hsub (sk h.1),h.2⟩,fun h => ?_⟩
      have hp : x∈graftCorner t.h P t.b := (local_eq t (by simp [ht])).symm ▸ h
      have far : s.b≤s.h x := by
        by_contra! hnear
        exact Set.disjoint_left.mp (hd t ht) (show x ∈ graftCorner s.h P₀ s.b from ⟨h.1,hnear.le⟩) h
      exact ⟨keep hp.1 far,h.2⟩
    obtain ⟨hconv,hrat,hinc,C,hC⟩ := ih hrest K (graft_convex ..)
      (graft_rational s.h s.a s.b hPr s.rational_cap hsec) (sk.trans hsub) touch
      (keep hx has) (fun t ht => habove t (by simp [ht]))
    refine ⟨hconv,hrat,hinc.trans sk,B+C,?_⟩
    intro k hk
    change ((dilatedLattice k (graftFamily L K)).ncard:ℚ) = _
    rw [hC k hk,show ((dilatedLattice k K).ncard:ℚ) = _ from hB k hk]
    simp only [List.map_cons,List.sum_cons,GraftSite.capCount,eval_add]
    ring

#print axioms graft_family_count
end
end KiwiLean.Wave3_7
