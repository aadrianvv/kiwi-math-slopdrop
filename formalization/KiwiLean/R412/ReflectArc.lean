import KiwiLean.R412.LocalLinks

/-!
# R412: orientation of physical coordinates

Reflection in the midpoint is an involutive isometry of each
closed interval. All journey lengths are unchanged, and the
tip relation transforms by precisely the same permutation as
the two vertex names.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a : Y}

def mirror (b : E → Bool) (w : E → ℝ) (e : E) (s : ℝ) :=
  if b e then w e-s else s

variable (b : E → Bool) {w : E → ℝ}

theorem mirror_twice (w : E → ℝ) (e : E) (t : ℝ) :
    mirror b w e (mirror b w e t) = t := by
  cases h : b e <;> simp [mirror,h]

theorem mirror_span (w : E → ℝ) (e : E) (s t : ℝ) :
    |mirror b w e s - mirror b w e t| = |s-t| := by
  cases h : b e <;> simp [mirror,h,abs_sub_comm]

theorem mirror_closed (hs : s ∈ Set.Icc 0 (w e)) :
    mirror b w e s ∈ Set.Icc 0 (w e) := by
  unfold mirror
  split
  · exact ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  exact hs

theorem mirror_open (hs : s ∈ Set.Ioo 0 (w e)) :
    mirror b w e s ∈ Set.Ioo 0 (w e) := by
  unfold mirror
  split
  · exact ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  exact hs

theorem mirror_tip (hu : H.Tip w e (mirror b w e s) u) :
    (H.turn b).Tip w e s u := by
  cases h : b e
  · simpa only [Tip,mirror,turn,h,Bool.false_eq_true,ite_false] using hu
  simp only [Tip,mirror,turn,h,ite_true] at hu ⊢
  rcases hu with ⟨hh,hv⟩|⟨hh,hv⟩
  · exact .inr ⟨by linarith,hv⟩
  exact .inl ⟨by linarith,hv⟩

def reflected (b : E → Bool) (O : Host Y E) (e : E) (s : ℝ) :=
  O.atPos e (mirror b O.length e s)

theorem mirror_cover (O : Host Y E) (y : Y) :
    ∃ e, ∃ t ∈ Set.Icc 0 (O.length e), y = reflected b O e t := by
  obtain ⟨e,s,hs,rfl⟩ := O.cover y
  exact ⟨_,_,mirror_closed b hs,by rw [reflected,mirror_twice]⟩

theorem mirror_aligned (A : H.Intrinsic O p) :
    (H.turn b).Aligned O.length (reflected b O) := by
  intro e s hs f t ht hh
  rcases A.aligned _ _ (mirror_closed b hs) _ _ (mirror_closed b ht) hh with
    ⟨rfl,he⟩|⟨u,hu,hv⟩
  · exact .inl ⟨rfl,Function.LeftInverse.injective (mirror_twice b O.length _) he⟩
  exact .inr ⟨u,mirror_tip b hu,mirror_tip b hv⟩

theorem mirror_journey {b' : Y} (h : Journey O.length O.atPos a b' s) :
    Journey O.length (reflected b O) a b' s := by
  induction h with
  | stay => exact .stay _
  | step e s t hs ht =>
    have hh : Journey O.length (reflected b O) _ _ _ := .step e _ _ (mirror_closed b hs) (mirror_closed b ht)
    rw [mirror_span] at hh
    simpa only [reflected,mirror_twice] using hh
  | join _ _ ih ih' => exact .join ih ih'

end Diagram
end KiwiLean.R412.Routing
