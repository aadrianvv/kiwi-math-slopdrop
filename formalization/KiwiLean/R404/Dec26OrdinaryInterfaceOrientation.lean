import KiwiLean.R404.Dec26OrdinaryHoneycombInterface
import KiwiLean.R398.KSHexEmbed
import Mathlib.Analysis.Real.Sqrt

/-! The orientation data refer to actual Euclidean sides, not an arbitrary
sign convention on abstract edges. Compute the signed area of both primal
centres around each of the three possible dual side directions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

def triCoords (v : Tri) : ℝ × ℝ := physicalCoords (plot (.inl v))
def siteCoords (v : Site) : ℝ × ℝ := (v.1,v.2)
def det3 (a b c : ℝ × ℝ) : ℝ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def cart (z : ℝ × ℝ) : ℝ × ℝ := (z.1+z.2/2,Real.sqrt 3*z.2/2)

theorem det3_cart (a b c : ℝ × ℝ) :
    det3 (cart a) (cart b) (cart c) = (Real.sqrt 3/2)*det3 a b c := by
  unfold det3 cart
  dsimp only
  ring

theorem axial_left (e : Step) :
    det3 (triCoords (first e)) (triCoords (last e)) (siteCoords (leftSite e)) = 1/3 := by
  obtain ⟨⟨⟨i,j⟩,k⟩,b⟩ := e
  cases b <;> fin_cases k <;>
    norm_num [det3,triCoords,coords_triangle,first,last,reverse,leftSite,siteCoords,
      triAt,sideShift,face₀,face₁,east,north] <;> ring

theorem physical_sides (e : Step) :
    det3 (cart (triCoords (first e))) (cart (triCoords (last e))) (cart (siteCoords (leftSite e))) = Real.sqrt 3/6 ∧
    det3 (cart (triCoords (first e))) (cart (triCoords (last e))) (cart (siteCoords (rightSite e))) = -(Real.sqrt 3/6) := by
  have inv := axial_left (reverse e)
  rw [first_reverse,last_reverse] at inv
  have neg : ∀ a b c : ℝ × ℝ, det3 a b c = - det3 b a c := by
    intro a b c
    unfold det3
    ring
  constructor
  · rw [det3_cart,axial_left]
    ring
  · rw [det3_cart,neg]
    change _ * (-det3 _ _ (siteCoords (leftSite (reverse e)))) = _
    rw [inv]
    ring

#print axioms axial_left
#print axioms physical_sides
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end
