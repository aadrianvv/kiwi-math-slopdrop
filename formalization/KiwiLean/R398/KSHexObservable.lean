import KiwiLean.R398.KSHexMidpoints
import KiwiLean.R398.KSStarClassify
import KiwiLean.R398.CardySCPhase
import KiwiLean.R398.CardyGridData

/-! # The finite KS observable at the literal physical midpoints
Its local algebra now identifies the single remaining planarity input:
three disjoint paths from a deleted star to the boundary must preserve
the cyclic order. From that input we obtain the actual triangular
contour sum, and hence the exact grid curl used by analytic interpolation. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped BigOperators Classical
noncomputable section

structure Anchors (V : Set Site) where
  mid : Fin 3 → Mid
  exposed : ∀ i, (face₀ (mid i)∈V ∧ face₁ (mid i)∉V) ∨ (face₁ (mid i)∈V ∧ face₀ (mid i)∉V)
  injective : Function.Injective mid

namespace Anchors

variable {V : Set Site} (A : Anchors V)

theorem active (i : Fin 3) : Active V (A.mid i) :=
  (A.exposed i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

def vertex (i : Fin 3) : Vertex V := middleVertex (A.active i)

def Good (m : Mid) : Prop := Active V m ∧ m∉Set.range A.mid

variable [Finite V]

theorem geometry {m : Mid} (h : A.Good m) : MarkGeometry (graph V) A.vertex (middleVertex h.1) :=
  { injective := fun _ _ e => A.injective (middleVertex_inj e)
    outside := by
      rintro ⟨i,eq⟩
      exact h.2 ⟨i,middleVertex_inj eq⟩
    trivalent := host_trivalent
    anchor_degree := fun _ => mid_hostDegree_le_two rfl
    moving_degree := mid_hostDegree_le_two rfl }

def midValue (m : {m : Mid // A.Good m}) : ℂ :=
  observable (A.geometry m.property) SC.τ

def F (p : ℂ) : ℂ :=
  if h : ∃ m : {m : Mid // A.Good m}, point m.val=p then A.midValue (Classical.choose h) else 0

theorem F_value {m : Mid} (h : A.Good m) :
    A.F (point m) = observable (A.geometry h) SC.τ := by
  let w : ∃ n : {n : Mid // A.Good n}, point n.val=point m := ⟨⟨m,h⟩,rfl⟩
  unfold F
  rw [dite_eq_left w]
  change A.midValue (Classical.choose w) = A.midValue ⟨m,h⟩
  rw [show Classical.choose w = ⟨m,h⟩ from Subtype.ext (point_injective (Classical.choose_spec w))]

theorem F_norm (p : ℂ) : ‖A.F p‖≤1 := by
  unfold F midValue
  split_ifs with h
  · exact observable_norm_le _ SC.tau_unit
  · simp

omit [Finite V] in
theorem good_of_interior {m : Mid} (l : face₀ m∈V) (r : face₁ m∈V) : A.Good m := by
  refine ⟨Or.inl l,?_⟩
  rintro ⟨i,rfl⟩
  exact (A.exposed i).elim (fun h => h.2 r) (fun h => h.2 l)

end Anchors

theorem tau_eq_sixty_sub_one : SC.τ = sixty-1 := by
  have ang : 2*Real.pi/3 = Real.pi - Real.pi/3 := by ring
  apply Complex.ext
  · rw [SC.τ,SC.dir_re,ang,Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num [sixty,Complex.sub_re]
  · rw [SC.τ,SC.dir_im,ang,Real.sin_pi_sub,Real.sin_pi_div_three]
    norm_num [sixty,Complex.sub_im]

theorem tau_sq_eq_neg_sixty : SC.τ^2 = -sixty := by
  have h := SC.tau_quad
  rw [tau_eq_sixty_sub_one] at h ⊢
  linear_combination h

/-- All three sides of the actual elementary site triangle are interior. -/
def Full {V : Set Site} (t : Tri) : Prop :=
  ∀ i : Fin 3, face₀ (sideAt t i)∈V ∧ face₁ (sideAt t i)∈V

namespace Anchors

variable {V : Set Site} [Finite V] (A : Anchors V)

/-- The cyclic ordering input need only hold for three actual
exterior paired branches, after deleting the three center half-edges. -/
def PlanarThrough : Prop :=
  ∀ (t : Tri) (full : Full (V := V) t),
    let live (i : Fin 3) : Active V (sideAt t i) := Or.inl (full i).1
    let m (i : Fin 3) := middleVertex (live (ccw i))
    let S := star t live
    ∀ (ξ : LoopFibre (graph V) (namedMarks A.vertex (m 0))) (π : Fin 3 → Fin 3),
      Function.Injective π →
      (∀ i, ((graph V).selected (S.erase ξ.val)).Reachable (m i) (A.vertex (π i))) →
      ∃ s : Fin 3, ∀ i, π i=i+s

theorem contour (h : A.PlanarThrough) (t : Tri) (full : Full (V := V) t) :
    A.F (point (sideAt t 0)) + SC.τ*A.F (point (sideAt t 2)) -
       sixty*A.F (point (sideAt t 1)) = 0 := by
  let live (i : Fin 3) : Active V (sideAt t i) := Or.inl (full i).1
  let G (i : Fin 3) := A.geometry (A.good_of_interior (full (ccw i)).1 (full (ccw i)).2)
  let S := star t live
  have center : ∀ j, left (half (live 0) t.2) ≠ A.vertex j := by
    intro j eq
    have z := congrArg Subtype.val eq
    change Sum.inl _ = Sum.inr _ at z
    cases z
  have z := S.observable_cancel_of_through_order G center SC.tau_cube (by
    linear_combination SC.tau_quad) (h t full)
  have f (i : Fin 3) : observable (G i) SC.τ = A.F (point (sideAt t (ccw i))) :=
    (A.F_value (A.good_of_interior (full (ccw i)).1 (full (ccw i)).2)).symm
  simp only [Fin.sum_univ_three,f,partnerWeight] at z
  norm_num [ccw,SC.tau_cube,tau_sq_eq_neg_sixty] at z
  have ne : SC.τ ≠ 0 := by
    intro z
    have a := SC.tau_cube
    simp [z] at a
  apply mul_left_cancel₀ ne
  rw [mul_zero]
  have t1 : SC.τ * sixty = -1 := by
    rw [← neg_neg sixty,← tau_sq_eq_neg_sixty,mul_neg,← pow_succ',SC.tau_cube]
  calc
    _ = SC.τ*A.F (point (sideAt t 0)) + (-sixty)*A.F (point (sideAt t 2)) +
        A.F (point (sideAt t 1)) := by
      rw [mul_sub,mul_add,← mul_assoc,← mul_assoc,← pow_two,tau_sq_eq_neg_sixty,t1]
      ring
    _ = _ := by simpa only [neg_mul] using z

theorem closedForm (h : A.PlanarThrough) : SC.Grid.ClosedForm V A.F := by
  intro p box
  have low : Full (V := V) (p,false) := by
    intro i
    fin_cases i
    · simpa [sideAt,face₀,face₁,east,north,SC.Grid.east,SC.Grid.north] using
        (show p∈V ∧ p+east∈V from ⟨box.1,box.2.1⟩)
    · simpa [sideAt,face₀,face₁,east,north,SC.Grid.east,SC.Grid.north] using
        (show p∈V ∧ p+north∈V from ⟨box.1,box.2.2.1⟩)
    · simpa [sideAt,face₀,face₁,east,north,SC.Grid.east,SC.Grid.north] using
        (show p+east∈V ∧ p+north∈V from ⟨box.2.1,box.2.2.1⟩)
  have up : Full (V := V) (p,true) := by
    intro i
    fin_cases i
    · simpa [sideAt,sideShift,face₀,face₁,east,north,SC.Grid.east,SC.Grid.north,add_right_comm] using
        (show p+north∈V ∧ p+east+north∈V from ⟨box.2.2.1,box.2.2.2⟩)
    · simpa [sideAt,sideShift,face₀,face₁,east,north,SC.Grid.east,SC.Grid.north] using
        (show p+east∈V ∧ p+east+north∈V from ⟨box.2.1,box.2.2.2⟩)
    · simpa [sideAt,sideShift,face₀,face₁,east,north,SC.Grid.east,SC.Grid.north] using
        (show p+east∈V ∧ p+north∈V from ⟨box.2.1,box.2.2.1⟩)
  have hz₀ := A.contour h (p,false) low
  have hz₁ := A.contour h (p,true) up
  simpa [SC.Grid.curl,SC.Grid.horizontal,SC.Grid.verticalForm,SC.Grid.east,SC.Grid.north,
     sideAt,sideShift,point,face₀,face₁,east,north,add_right_comm] using
    (show A.F (middle p (p+east)) + sixty*A.F (middle (p+east) (p+east+north)) -
        sixty*A.F (middle p (p+north)) - A.F (middle (p+north) (p+east+north))=0 from by
      simp only [sideAt,sideShift,point,face₀,face₁] at hz₀ hz₁
      simp [add_right_comm] at hz₀ hz₁
      linear_combination hz₀ - hz₁)

#print axioms F_norm
#print axioms contour
#print axioms closedForm

end Anchors
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
