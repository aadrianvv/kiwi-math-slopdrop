import KiwiLean.R412.OwnerBundle

/-!
# R412: the augmented inverse bound (2)

The attached graph has a genuine interpolation onto the
rescaled continuous target. Its old subgraph is isometric.
Throat tests on original samples are unchanged, and no new
vertex is in any of the measurement collars.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {h i : ℕ} {S : Finset E} {T : Host Z E}
  {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}
  {R : H.Readout O p F D}

namespace Posts.Owners
open Spread

variable {J : ℝ} {M : ∀ l : Long S, R.Marks l.val J} (W : Owners M B)

theorem connected : W.source.Connected :=
  Hair.connected G _ R.connected

theorem old_dist (x y : X) : W.source.dist (.inl x) (.inl y) = G.dist x y := by
  exact_mod_cast (show (W.source.dist (.inl x) (.inl y) : ℝ) = G.dist x y from
    Hair.old_dist G _ R.connected x y)

theorem detects (l : Long S) (k : Fin 3) {x : X}
    (hx : gd W.source (.inl ((M l).mark (throat k))) (.inl x) ≤ 100*D)
    (hf : 10*D < gd W.source (.inl ((M l).mark (throat k))) (.inl x)) :
    W.source.dist (.inl x) (.inl ((M l).probe (throat k))) <
      W.source.dist (.inl ((M l).mark (throat k))) (.inl ((M l).probe (throat k))) ↔
      R.pos ((M l).mark (throat k)) < R.pos x := by
  rw [W.old_dist,W.old_dist]
  rw [gd,W.old_dist] at hx hf
  exact (M l).signs _ hx hf

variable [Fintype E] (U : H.Prepared O F D h i S T z B)

include U

theorem five (hh : 2 ≤ h) (hd : 1 ≤ D)
    (x y : X ⊕ H.Pegs O.length S) (hxy : dist (W.embedding.send x) (W.embedding.send y) ≤ 5) :
    gd W.source x y ≤ unit h (radix h^i*D) := by
  apply Hair.five W.wire R.connected _ U.local_inv x y hxy
  have hm : 1 ≤ radix h^i*D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (radix_one h)) hd
  have hu := unit_min hh (zero_le_one.trans hm)
  linarith [mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 10*((h:ℝ)+1)),Nat.cast_nonneg (α := ℝ) h]

theorem tracks :
    Nonempty (Tracks W.embedding T (unit h (radix h^i*D)) ((E × E × Bool) ⊕ H.Pegs O.length S)) := by
  obtain ⟨Q⟩ := U.tracked
  exact Hair.tracked W.wire R.connected Q

end Posts.Owners

open Spread

namespace Prepared

variable [Fintype E] (U : H.Prepared O F D h i S T z B)

include U in
theorem augmented (hc : H.Whole) (R : H.Readout O p F D) (hh : 2 ≤ h) (hd : 1 ≤ D) :
    ∃ M : ∀ l : Long S, R.Marks l.val (marker h (radix h^i*D)),
    ∃ W : Posts.Owners M B, W.source.Connected ∧
      (∀ x y, dist (W.embedding.send x) (W.embedding.send y) ≤ 5 →
        gd W.source x y ≤ unit h (radix h^i*D)) ∧
      (∀ l k a, 500*marker h (radix h^i*D) <
        gd W.source (.inl ((M l).mark (Posts.throat k))) (.inr a)) ∧
      Nonempty (Tracks W.embedding T (unit h (radix h^i*D))
        ((E × E × Bool) ⊕ H.Pegs O.length S)) := by
  let M := fun l : Long S => Classical.choice (U.marks R hh l.property)
  obtain ⟨W⟩ := Posts.bundle M U hc
  exact ⟨M,W,W.connected,W.five U hh hd,W.far hc,W.tracks U⟩

end Prepared
end Diagram
end KiwiLean.R412.Routing
