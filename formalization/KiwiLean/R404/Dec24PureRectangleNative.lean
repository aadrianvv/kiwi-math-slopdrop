import KiwiLean.R404.TriangularRectAffineSquare
import KiwiLean.R404.TriangularRectangleWalkDrawing
import KiwiLean.R404.Dec24PureRectDiskWings

/-! Native opposite-side intersection for arbitrary integer
rectangles on the triangular lattice. The affine map is used only
on the polygonal drawings, never to change the lattice graph. -/

noncomputable section

open Set Real Complex Function
open KiwiLean.R404.Triangular.PureRectangle
open scoped ENNReal Classical Topology

namespace KiwiLean.R404.Triangular

theorem latticeRectangleCrossingsIntersect_pure : LatticeRectangleCrossingsIntersect := by
  intro a b c d U V u v x y hab hcd hu hv hx hy hU hV
  let W := latticeAxisRectangle a b c d
  let A := {z | Walk (U ∩ W) u z}
  let B := {z | Walk (V ∩ W) x z}
  by_contra hNo
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun z hz₁ hz₂ => hNo ⟨z,hz₁,hz₂⟩
  have hAW : A ⊆ W := fun _ h => h.target_mem.2
  have hBW : B ⊆ W := fun _ h => h.target_mem.2
  have hWalkA₀ : Walk ((U ∩ W) ∩ A) u v := hU.restrict_of_component (fun _ hw => hw)
  have hWalkB₀ : Walk ((V ∩ W) ∩ B) x y := hV.restrict_of_component (fun _ hw => hw)
  have hWalkA : Walk A u v := hWalkA₀.mono Set.inter_subset_right
  have hWalkB : Walk B x y := hWalkB₀.mono Set.inter_subset_right
  let F := rectToHalfSquare a b c d
  have hC : Continuous F := rectToHalfSquare_continuous a b c d
  have hInj : Injective F := rectToHalfSquare_injective hab hcd
  let S := F '' rectangularWalkDrawing A
  let T := F '' rectangularWalkDrawing B
  have hS : S ⊆ diskHalfSquare := by
    rintro z ⟨p,hp,rfl⟩
    exact rectToHalfSquare_mem hab hcd (rectangularWalkDrawing_subset_rectangle hAW hp)
  have hT : T ⊆ diskHalfSquare := by
    rintro z ⟨p,hp,rfl⟩
    exact rectToHalfSquare_mem hab hcd (rectangularWalkDrawing_subset_rectangle hBW hp)
  have hST : Disjoint S T := by
    apply Set.disjoint_left.mpr
    rintro z ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    exact Set.disjoint_left.mp (rectangularWalkDrawing_disjoint hAB) hp (hInj he ▸ hq)
  have p : JoinedIn S (F (sitePoint u)) (F (sitePoint v)) := hWalkA.joinedIn_drawing.map hC.continuousOn
  have q : JoinedIn T (F (sitePoint x)) (F (sitePoint y)) := hWalkB.joinedIn_drawing.map hC.continuousOn
  have hL : (F (sitePoint u)).re = -(1/2:ℝ) := by
    simp only [F,rectToHalfSquare_re,sitePoint]
    rw [hu,sub_self,zero_div,zero_sub]
  have hR : (F (sitePoint v)).re = (1/2:ℝ) := by
    have H : (b:ℝ) ≠ a := by exact_mod_cast hab.ne'
    simp only [F,rectToHalfSquare_re,sitePoint]
    rw [hv,div_self (sub_ne_zero.mpr H)]
    norm_num
  have hB : (F (sitePoint x)).im = -(1/2:ℝ) := by
    simp only [F,rectToHalfSquare_im,sitePoint]
    rw [hx,sub_self,zero_div,zero_sub]
  have hT' : (F (sitePoint y)).im = (1/2:ℝ) := by
    have H : (d:ℝ) ≠ c := by exact_mod_cast hcd.ne'
    simp only [F,rectToHalfSquare_im,sitePoint]
    rw [hy,div_self (sub_ne_zero.mpr H)]
    norm_num
  exact squareOppositePaths_not_disjoint hS hT hST hL hR hB hT' p q

#print axioms latticeRectangleCrossingsIntersect_pure

end KiwiLean.R404.Triangular

