import KiwiLean.R412.RationalSharing

/-! Renaming the private vertices, edges and leaves of a candidate panel
preserves the *values* computed by every sharing/classification call, even
on an invalid physical guess and even at a rational equality or a tie.
The draw uses source vertices and global edges only, so no tape is changed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open Finset
namespace KiwiLean.R412.Perturbation.Exact

namespace Cuts
variable {V F K V' F' K' : Type} [Fintype F] [Fintype F'] (Q : Cuts V F)
  (i : V' ≃ V) (j : F' ≃ F) (t : K' ≃ K)

def relabel : Cuts V' F' where
  side f x := Q.side (j f) (i x)
  u f := i.symm (Q.u (j f))
  v f := i.symm (Q.v (j f))
  cost f := Q.cost (j f)

theorem relabel_distance (x y : V') :
    (Q.relabel i j).distance x y = Q.distance (i x) (i y) :=
  j.sum_comp (fun f => if Q.side f (i x) = Q.side f (i y) then (0:ℚ) else Q.cost f)

variable (o : V) (leaf : K → V) (g : F) (a b : K) (z : F → ℚ)
abbrev privateLeaf := fun x => i.symm (leaf (t x))

theorem relabel_radius (u : K') :
    (Q.relabel i j).radius (i.symm o) (privateLeaf i t leaf) (z ∘ j) u =
      Q.radius o leaf z (t u) := by
  simp only [radius,relabel_distance,privateLeaf,Equiv.apply_symm_apply]
  congr 2
  simpa only [relabel,Equiv.apply_symm_apply,Function.comp_apply] using
    j.sum_comp (fun f => if Q.side f (leaf (t u)) then z f else (0:ℚ))

theorem relabel_pair (u v : K') :
    (Q.relabel i j).pair (i.symm o) (privateLeaf i t leaf) (z ∘ j) u v =
      Q.pair o leaf z (t u) (t v) := by
  simp only [pair,relabel_radius,relabel_distance,privateLeaf,Equiv.apply_symm_apply]

theorem relabel_point (x : V') :
    (Q.relabel i j).point (i.symm o) (privateLeaf i t leaf) (t.symm a) (t.symm b) (z ∘ j) x =
      Q.point o leaf a b z (i x) := by
  simp only [point,relabel_pair,relabel_distance,relabel_radius,privateLeaf,Equiv.apply_symm_apply]

theorem relabel_owns [Fintype K] [Fintype K'] :
    (Q.relabel i j).owns (i.symm o) (privateLeaf i t leaf) (j.symm g) (t.symm a) (t.symm b) (z ∘ j) =
      Q.owns o leaf g a b z := by
  apply Bool.eq_iff_iff.mpr
  have u (f : F') : i ((Q.relabel i j).u f) = Q.u (j f) := i.apply_symm_apply _
  have v (f : F') : i ((Q.relabel i j).v f) = Q.v (j f) := i.apply_symm_apply _
  have cost (f : F') : (Q.relabel i j).cost f = Q.cost (j f) := rfl
  simp only [owns,decide_eq_true_iff,relabel_pair,relabel_point,u,v,cost,Equiv.apply_symm_apply]
  exact and_congr (⟨fun h x y => by simpa only [Equiv.apply_symm_apply] using h (t.symm x) (t.symm y),
    fun h x y => h (t x) (t y)⟩) Iff.rfl

end Cuts

#print axioms Cuts.relabel_distance
#print axioms Cuts.relabel_point
#print axioms Cuts.relabel_owns
end KiwiLean.R412.Perturbation.Exact
