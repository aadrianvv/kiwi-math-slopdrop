import KiwiLean.R412.LocalLinks

/-!
# R412: the length infimum on glued intervals

No shortest-path supplier is required. A discrete nonrepeating
connector gives nonemptiness. Closed interval reachability
is then completed by taking the infimum of finite itineraries.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E Y : Type*}

namespace Diagram

structure Glued (H : Diagram V E) (w : E → ℝ) (P : E → ℝ → Y) (p : V → Y) : Prop where
  positive : ∀ e, 0 < w e
  start : ∀ e, P e 0 = p (H.src e)
  finish : ∀ e, P e (w e) = p (H.dst e)
  cover : ∀ y, ∃ e, ∃ a ∈ Set.Icc 0 (w e), y = P e a
  aligned : H.Aligned w P
  conn : ∀ u v, ∃ S, H.Linked S u v

def gauge (w : E → ℝ) (P : E → ℝ → Y) (x y : Y) :=
  sInf {d | Journey w P x y d}

namespace Glued

variable {H : Diagram V E} {w : E → ℝ} {P : E → ℝ → Y} {p : V → Y}
  (A : H.Glued w P p)

theorem paid {x y : Y} {d : ℝ} (hd : Journey w P x y d) : gauge w P x y ≤ d :=
  csInf_le (show BddBelow {a | Journey w P x y a} from
    ⟨0,fun _ ha => Journey.nn ha⟩) hd

include A

theorem at_tip {e : E} {s : ℝ} {u : V} (hs : H.Tip w e s u) : P e s = p u := by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact A.start e
  exact A.finish e

theorem traverse {S : Finset E} {x y : V} (h : H.Visits S x y) :
    ∃ d, Journey w P (p x) (p y) d := by
  have he (e : E) : Journey w P (p (H.src e)) (p (H.dst e)) |0-w e| := by
    rw [← A.start e,← A.finish e]
    exact .step e _ _ ⟨le_rfl,(A.positive _).le⟩ ⟨(A.positive _).le,le_rfl⟩
  induction h with
  | stay => exact ⟨_,.stay _⟩
  | forward e => exact ⟨_,he e⟩
  | backward e => exact ⟨_,(he e).flip⟩
  | join _ _ _ ih ih' =>
    obtain ⟨_,h₁⟩ := ih
    obtain ⟨_,h₂⟩ := ih'
    exact ⟨_,.join h₁ h₂⟩

theorem journeys (x y : Y) : {d | Journey w P x y d}.Nonempty := by
  obtain ⟨e,s,hs,rfl⟩ := A.cover x
  obtain ⟨f,t,ht,rfl⟩ := A.cover y
  obtain ⟨_,ha⟩ := A.conn (H.src e) (H.src f)
  obtain ⟨_,_,hb⟩ := ha.route
  obtain ⟨_,h⟩ := A.traverse hb
  rw [← A.start e,← A.start f] at h
  exact ⟨_,Journey.join (.join (.step e _ _ hs ⟨le_rfl,(A.positive _).le⟩) h)
    (.step f _ _ ⟨le_rfl,(A.positive _).le⟩ ht)⟩

theorem lower {x y : Y} {d : ℝ} (hd : ∀ a, Journey w P x y a → d ≤ a) :
    d ≤ gauge w P x y := le_csInf (A.journeys x y) hd

theorem approx {x y : Y} {r : ℝ} (h : gauge w P x y < r) :
    ∃ a < r, Journey w P x y a := by
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt (A.journeys x y) h
  exact ⟨a,ha',ha⟩

theorem refl (x : Y) : gauge w P x x = 0 :=
  (paid (.stay x)).antisymm (A.lower fun _ h => h.nn)

theorem swap (x y : Y) : gauge w P x y = gauge w P y x :=
  le_antisymm (A.lower fun _ h => paid h.flip) (A.lower fun _ h => paid h.flip)

theorem triangle (x y z : Y) : gauge w P x z ≤ gauge w P x y + gauge w P y z := by
  rw [← sub_le_iff_le_add]
  apply A.lower
  intro a ha
  rw [sub_le_iff_le_add',← sub_le_iff_le_add]
  exact A.lower fun b hb => sub_le_iff_le_add'.mpr (paid (ha.join hb))

end Glued
end Diagram
end KiwiLean.R412.Routing
