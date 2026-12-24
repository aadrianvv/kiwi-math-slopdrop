import KiwiLean.R412.TiledHost
import KiwiLean.R412.AugmentedInverse

/-!
# R412: the physical tripartition at the measured positions

The selected arclength origins are computed from the actual
scaled sample positions, not from guessed graph distances.
The ambient graph, all edge images and the inverse inequality
remain unchanged by the target reparametrization.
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

variable {C : Type*} {S : Finset E} {J : ℝ} {R : H.Readout O p F D}

namespace Posts

variable {h i : ℕ} {T : Host Z E}
  {z : V ⊕ ↥(H.deleted O.length S) → Z}
  {B : H.Bent O S h T (fun x => z (.inl x))}

variable (M : ∀ l : Long S, R.Marks l.val J) (L : H.Fold O.length S h T (fun x => z (.inl x)))
  (hj : 10*((h:ℝ)+1)*D ≤ J)

def cuts : Incisions T.length S where
  positive := L.positive_length
  fst l := R.pos ((M l).mark 1)/((h:ℝ)+1)
  snd l := R.pos ((M l).mark 3)/((h:ℝ)+1)
  left l := lt_trans (by norm_num : (0:ℝ)<10) ((M l).left hj 1)
  ord l := lt_trans (by linarith : R.pos ((M l).mark 1)/((h:ℝ)+1) <
      R.pos ((M l).mark 1)/((h:ℝ)+1)+10)
    ((M l).spacing hj 1 3 (by decide))
  right l := lt_trans (by linarith : R.pos ((M l).mark 3)/((h:ℝ)+1) <
      R.pos ((M l).mark 3)/((h:ℝ)+1)+10)
    ((M l).right hj L l.property 3)

theorem at_cuts (B : H.Bent O S h T (fun x => z (.inl x))) :
    (cuts M L hj).point z = points M B := by
  funext a
  rcases a with a|⟨l,b⟩
  · rfl
  change _ = (B.push F).send ((M l).mark (cut b))
  rw [(M l).image B l.property]
  cases b <;> rfl

def seamTime (l : Long S) (k : Fin 3) :=
  R.pos ((M l).mark (throat k))/((h:ℝ)+1) - (cuts M L hj).low (.inr (l,k))

theorem margins (l : Long S) (k : Fin 3) :
    10 < seamTime M L hj l k ∧
    seamTime M L hj l k + 10 < (cuts M L hj).arcs.length (.inr (l,k)) := by
  let a (i : Fin 5) := R.pos ((M l).mark i)/((h:ℝ)+1)
  have he (i j : Fin 5) (hh : i < j) : a i+10 < a j := (M l).spacing hj _ _ hh
  fin_cases k
  · change 10 < a 0 - 0 ∧ a 0 - 0 + 10 < a 1 - 0
    rw [sub_zero,sub_zero]
    exact ⟨(M l).left hj _,he 0 1 (by decide)⟩
  · change 10 < a 2 - a 1 ∧ a 2 - a 1 + 10 < a 3 - a 1
    constructor <;> linarith [he 1 2 (by decide),he 2 3 (by decide)]
  change 10 < a 4 - a 3 ∧ a 4 - a 3 + 10 < T.length l.val - a 3
  have hh : a 4+10 < T.length l.val := (M l).right hj L l.property 4
  constructor <;> linarith [he 3 4 (by decide)]

theorem seam_image (B : H.Bent O S h T (fun x => z (.inl x))) (l : Long S) (k : Fin 3) :
    (cuts M L hj).arcs.atPos T.atPos (.inr (l,k)) (seamTime M L hj l k) =
    (B.push F).send ((M l).mark (throat k)) := by
  rw [(M l).image B l.property]
  change T.atPos l.val ((cuts M L hj).low (.inr (l,k)) + (_ - _)) = _
  rw [add_comm,sub_add_cancel]

end Posts
end Diagram
end KiwiLean.R412.Routing
