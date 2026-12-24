import KiwiLean.R400.BEJordanBoundary

/-!
# Inputs to the boundary-extended Riemann mapping theorem

Everything here refers to the compactified Bergweiler–Eremenko
quadrilateral. We verify the donor-facing geometry, and in particular
that the prescribed image of the upper half-plane's infinity is the
actual point `0` of the frontier.
-/

namespace KiwiLean.R400.BEJordanInputs

open Complex Set Metric
open BEJordanBoundary BECompactQuadrilateral ReflectedSlit

theorem compactDomain_subset_unitBall : compactDomain ⊆ ball (0 : ℂ) 1 := by
  rintro _ ⟨z, hz, rfl⟩
  exact mem_ball_zero_iff.mpr (norm_compactify_lt_one hz.1)

theorem compactDomain_isBounded : Bornology.IsBounded compactDomain :=
  isBounded_ball.subset compactDomain_subset_unitBall

theorem compactDomain_isConnected : IsConnected compactDomain := by
  have cont : ContinuousOn compactify quadrilateral := by
    unfold compactify
    refine (by fun_prop : ContinuousOn (fun z : ℂ => z+I) quadrilateral).inv₀ ?_
    intro z hz eq
    have h := congrArg Complex.im eq
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h
    have pos : 0 < z.im := hz.1
    linarith only [h, pos]
  exact quadrilateral_isSimplyConnected.isPathConnected.isConnected.image _ cont

private theorem triangleFrontier_mark (q : ℂ) (hq : q ∈ triangle)
    (notStrict : ¬ (0 < q.re ∧ 0 < q.im ∧ q.re+2*q.im<2)) :
    q ∈ frontier triangle :=
  ⟨subset_closure hq, fun hin => notStrict ((mem_interior_triangle _).1 hin)⟩

/-- The point of the target that must be assigned to the source infinity. -/
theorem zero_mem_compactDomain_frontier : 0 ∈ frontier compactDomain := by
  rw [← compactFromTriangle_image_frontier]
  refine ⟨I, triangleFrontier_mark I ?_ (by simp), compactFromTriangle_marks.2.2.2⟩
  norm_num [triangle]

/-- The three remaining vertices really are finite points of the frontier
in the same compact coordinate as the infinity normalization. -/
theorem marked_finite_frontier :
    (I : ℂ)⁻¹ ∈ frontier compactDomain ∧
    (1 + I : ℂ)⁻¹ ∈ frontier compactDomain ∧
    (2 + I : ℂ)⁻¹ ∈ frontier compactDomain := by
  rw [← compactFromTriangle_image_frontier]
  refine ⟨⟨0, triangleFrontier_mark 0 ?_ (by simp), compactFromTriangle_marks.1⟩,
    ⟨1, triangleFrontier_mark 1 ?_ (by simp), compactFromTriangle_marks.2.1⟩,
    ⟨2, triangleFrontier_mark 2 ?_ (by norm_num), compactFromTriangle_marks.2.2.1⟩⟩ <;>
    norm_num [triangle]

end KiwiLean.R400.BEJordanInputs
