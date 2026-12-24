import KiwiLean.R412.LocalLinks

/-!
# R412: the scalar cut of a physical interval forest

Every active edge separates its two ends. Give all other
edges the constant value of their side, retaining the actual
parameter on the selected edge. The formula is independent of
the chosen representation of an endpoint.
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
  {u v : V} {s t : ℝ} {a b : Y}

def leftOf (H : Diagram V E) (A : Finset E) (e : E) (v : V) :=
  H.Linked (A.erase e) (H.src e) v

def pinValue (H : Diagram V E) (A : Finset E) (w : E → ℝ) (e : E) (v : V) :=
  if H.leftOf A e v then 0 else w e

def rod (H : Diagram V E) (A : Finset E) (w : E → ℝ) (e f : E) (s : ℝ) :=
  if f = e then s else H.pinValue A w e (H.src f)

variable {w : E → ℝ}

theorem left_of_src : H.leftOf A e (H.src e) := Linked.refl _

theorem Forest.not_left (h : H.Forest A) (he : e ∈ A) :
    ¬H.leftOf A e (H.dst e) := h _ he

theorem left_other (hf : f ∈ A) (hn : f ≠ e) :
    H.leftOf A e (H.src f) ↔ H.leftOf A e (H.dst f) := by
  have hh : H.Linked (A.erase e) (H.src f) (H.dst f) := .edge (mem_erase.mpr ⟨hn,hf⟩)
  exact ⟨fun h => Linked.trans h hh,fun h => Linked.trans h hh.symm⟩

theorem pin_other (hf : f ∈ A) (hn : f ≠ e) :
    H.pinValue A w e (H.src f) = H.pinValue A w e (H.dst f) := by
  simp only [pinValue,left_other hf hn]

theorem Forest.rod_tip (h : H.Forest A) (he : e ∈ A) (hf : f ∈ A)
    (ht : H.Tip w f s v) : H.rod A w e f s = H.pinValue A w e v := by
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> by_cases hh : f = e
  · subst f
    rw [rod,ite_eq_left rfl,pinValue,ite_eq_left left_of_src]
  · rw [rod,ite_eq_right hh]
  · subst f
    rw [rod,ite_eq_left rfl,pinValue,ite_eq_right (h.not_left he)]
  rw [rod,ite_eq_right hh,pin_other hf hh]

theorem pin_pair (H : Diagram V E) (A : Finset E) (w : E → ℝ) (e : E) (v : V) :
    H.pinValue A w e v = 0 ∨ H.pinValue A w e v = w e := by
  unfold pinValue
  split <;> simp

theorem rod_valid (h : 0 ≤ w e) (ht : t ∈ Set.Icc 0 (w f)) :
    H.rod A w e f t ∈ Set.Icc 0 (w e) := by
  rcases eq_or_ne f e with rfl|hn
  · rwa [rod,ite_eq_left rfl]
  rw [rod,ite_eq_right hn]
  rcases H.pin_pair A w e (H.src f) with hu|hu <;> simp [hu,h]

theorem rod_inside (h : H.rod A w e f t ∈ Set.Ioo 0 (w e)) :
    f = e ∧ H.rod A w e f t = t := by
  rcases eq_or_ne f e with rfl|hn
  · exact ⟨rfl,ite_eq_left rfl⟩
  rw [rod,ite_eq_right hn] at h
  rcases H.pin_pair A w e (H.src f) with hu|hu
  · exact (h.1.ne' hu).elim
  exact (h.2.ne hu).elim

theorem rod_continuous (H : Diagram V E) (A : Finset E) (w : E → ℝ) (e f : E) :
    Continuous (H.rod A w e f) := by
  by_cases hn : f = e
  · rw [show H.rod A w e f = id from funext fun _ => ite_eq_left hn]
    exact continuous_id
  have hh : H.rod A w e f = fun _ => H.pinValue A w e (H.src f) :=
    funext fun _ => ite_eq_right hn
  rw [hh]
  exact continuous_const

end Diagram
end KiwiLean.R412.Routing
