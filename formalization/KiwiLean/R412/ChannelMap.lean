import KiwiLean.R412.DyadicArray

/-!
# R412: affine readers of the common private grid

An oriented local edge has a base label, a direction and a shift
(which can include a nominal length and a terminal prolongation).
A star uses each label at most once. Different stars may therefore
share exactly the same noise variable, up to orientation.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Perturbation

structure ChannelMap (G F : Type*) where
  name : F ↪ G
  reverse : F → Bool
  shift : F → ℝ

namespace ChannelMap

variable {X G : Type*} {F : Type} (P : ChannelMap G F)

def read (g : G) : Option F :=
  if h : ∃ f, g = P.name f then some h.choose else none

theorem once (g : G) (f : F) : P.read g = some f ↔ g = P.name f := by
  unfold read
  split
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun hg =>
      P.name.injective (h.choose_spec.symm.trans hg)⟩
  · next h => exact iff_of_false (by simp) (fun hg => h ⟨f,hg⟩)

def direction (f : F) : ℝ := if P.reverse f then -1 else 1

theorem unit (f : F) : |P.direction f| = 1 := by unfold direction; split <;> norm_num

variable (s : G → X → ℝ) (Y : G → Finset X) (A : ℝ)

def reader : Reader X G F where
  read := P.read
  base := P.name
  once := P.once
  forbidden e := Y (P.name e)
  initial x e := P.shift e + P.direction e * (A*s (P.name e) x)
  sign := P.direction
  unit := P.unit

theorem jump (hA : 0 ≤ A) (f : F) (x y : X) :
    |(P.reader s Y A).initial x f - (P.reader s Y A).initial y f| =
      A*|s (P.name f) x - s (P.name f) y| := by
  simp only [reader,add_sub_add_left_eq_sub,← mul_sub,abs_mul,P.unit,one_mul,abs_of_nonneg hA]

variable [Fintype X] [Fintype G] {D : PseudoMetricSpace X} {l M m : ℕ}
    (U : Series D l M)

def identity (G : Type*) : ChannelMap G G := ⟨Function.Embedding.refl G,fun _ => false,fun _ => 0⟩

theorem same_noise {G : Type} [Fintype G] (P : ChannelMap G F)
    (s : G → X → ℝ) (Y : G → Finset X) (A : ℝ)
    (x : X) (σ : Slots X G l M → Fin m) (f : F) :
    (U.array (P.reader s Y A)).noise x σ f =
    (U.array ((identity G).reader s Y A)).noise x σ (P.name f) := by
  apply sum_congr rfl
  intro t _
  have he : (U.array (P.reader s Y A)).channel t = some f ↔
      (U.array ((identity G).reader s Y A)).channel t = some (P.name f) :=
    (P.once t.1 f).trans (((identity G).once t.1 (P.name f)).symm)
  simp only [Cells.multiplier,he]
  rfl

end ChannelMap
end KiwiLean.R412.Perturbation
