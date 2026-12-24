import KiwiLean.S0047.EnlargedPacketImage
import OAI.RepresentationTheory.Saxl.PositionSplit

/-! Simultaneous ordered colours rather than one binary packet. A map
on one allocation that is equivariant only under its actual stabilizer
already gives a global occurrence in the projection of the selected
packet space. The projection need not preserve individual summands.
Consequently such a local map certifies both flip signs on the transpose.
See OAI Saxl, CyclicSector, for the binary-sector averaging argument. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl

def wordColors {n d : ℕ} {I : Type*} (c : Fin n → I) (q : Fin d → I)
    (w : Fin n → Fin d) : Prop := ∀ j, q (w j) = c j

theorem fiber_image {n d : ℕ} {I X : Type*} [AddCommGroup X] [Module ℂ X]
    (ρ : Representation ℂ (Permut n) X) (S : Subrepresentation (wordRep n d))
    (c : Fin n → I) (q : Fin d → I) (f : X →ₗ[ℂ] WordSpace n d) (nonzero : f ≠ 0)
    (equiv : ∀ g ∈ fiberGroup c, ∀ x, f (ρ g x) = wordRep n d g (f x))
    (image : ∀ x, f x ∈ S) (support : ∀ x w, f x w ≠ 0 → wordColors c q w) :
    ∃ F : Representation.IntertwiningMap ρ S.toRepresentation, F ≠ 0 := by
  classical
  let Q := coordinateProjection (wordColors c q)
  have keep (x : X) : Q (f x) = f x := by
    ext w
    change (if wordColors c q w then f x w else 0) = _
    split_ifs with h
    · rfl
    · exact (not_ne_iff.mp (fun h' => h (support x w h'))).symm
  have kill (g : Permut n) (out : g ∉ fiberGroup c) (x : X) :
      Q (wordRep n d g (f x)) = 0 := by
    ext w
    change (if wordColors c q w then f x (w ∘ g) else 0) = 0
    split_ifs with hw
    · by_contra hn
      have hh := support x (w ∘ g) hn
      exact out (fun i => (hw (g i)).symm.trans (hh i))
    · rfl
  let A := averagedMap ρ (wordRep n d) f
  have nz : A ≠ 0 := sector_average_nonzero ρ (wordRep n d) (fiberGroup c) f nonzero equiv Q keep kill
  have mem (x : X) : A x ∈ S := by
    rw [show A x = _ from averagedMap_apply ρ (wordRep n d) f x]
    exact Submodule.sum_mem _ (fun g _ => S.apply_mem_toSubmodule g (image _))
  let F : Representation.IntertwiningMap ρ S.toRepresentation := {
    toLinearMap := A.toLinearMap.codRestrict _ mem
    isIntertwining' g := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (LinearMap.congr_fun (A.isIntertwining' g) x) }
  refine ⟨F, ?_⟩
  intro z
  apply nz
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (congrArg (fun l => l x) z)

theorem transposed_of_local_packet {n d k h : ℕ} {α β : YoungDiagram}
    (a : Tableau n α) (self : α.transpose = α) (t : Tableau n β)
    (P : Representation.IntertwiningMap (selectedRep a k h).toRepresentation (wordRep n d))
    {I : Type*} (c : Fin n → I) (q : Fin d → I) (f : Specht t →ₗ[ℂ] WordSpace n d) (nonzero : f ≠ 0)
    (equiv : ∀ g ∈ fiberGroup c, ∀ x, f (spechtRep t g x) = wordRep n d g (f x))
    (image : ∀ x, f x ∈ P.range) (support : ∀ x w, f x w ≠ 0 → wordColors c q w) :
    ∀ p : Bool, 0 < signedMultiplicity a (transposeTableau t) p := by
  obtain ⟨F, nz⟩ := fiber_image (spechtRep t) P.range c q f nonzero equiv image support
  exact transposed_of_packet_image a self t P F nz

#print axioms transposed_of_local_packet
end
end KiwiLean.S0047.Allocation
