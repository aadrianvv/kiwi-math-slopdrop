import KiwiLean.R412.EdgeWindows
import KiwiLean.R412.RoutedLayout

/-!
# R412: compressing a temporary trip to a bounded segment itinerary

Walk backwards from the destination. At a switch the entering
position is one of two ends of the next course. Record the pair
(edge, end) once. A repeated pair can use the previously recorded
continuation, even if the temporary graph contains zero lengths
or the two visits name different tied vertices. Consecutive uses
of one edge are absorbed by the real triangle inequality.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Temporary

variable {X E : Type*} (Y : Temporary X E) (C : E → Course X) (U : ℝ)

def Copies : Prop :=
  ∀ e x, Y.onEdge e x → x ∈ (C e).order ∧ (C e).pos x = Y.pos e x

namespace Copies

def port (k : E × Bool) : ℝ := if k.2 then Y.length k.1 else 0

def Exit (z : X) (e : E) (p c : ℝ) (n : ℕ) :=
  ∀ u, Y.onEdge e u → |Y.pos e u-p| + c ≤ U → ∃ m ≤ n, Across C U u z m

def Book (z : X) (S : Finset (E × Bool)) (c : ℝ) :=
  ∀ k ∈ S, Exit Y C U z k.1 (port Y k) c S.card

variable {Y C U} {x y z : X} {e f : E} {c : ℝ} {S : Finset (E × Bool)}

theorem Exit.weaken {p q d : ℝ} {m n : ℕ} (H : Exit Y C U z e p c m)
    (hc : |q-p| + c ≤ d) (hm : m ≤ n) : Exit Y C U z e q d n := by
  intro u hu hb
  obtain ⟨k,hk,h⟩ := H u hu (by linarith [abs_sub_le (Y.pos e u) q p])
  exact ⟨k,hk.trans hm,h⟩

theorem Book.weaken {d : ℝ} (H : Book Y C U z S c) (hd : c ≤ d) :
    Book Y C U z S d := fun k hk =>
  (H k hk).weaken (by simpa only [sub_self,abs_zero,zero_add]) le_rfl

theorem record (A : Book Y C U z S c)
    (H : Exit Y C U z f (Y.pos f y) c (S.card+1))
    (hf : Y.onEdge f y) (he : Y.onEdge e y) (hne : f ≠ e) :
    ∃ B, Book Y C U z B c ∧ (c ≤ U → ∃ m ≤ B.card, Across C U y z m) := by
  have hh : ∃ k : E × Bool, k.1 = f ∧ port Y k = Y.pos f y := by
    rcases Y.shared f e y hne hf he with h|h
    · exact ⟨(f,false),rfl,h.symm⟩
    exact ⟨(f,true),rfl,h.symm⟩
  obtain ⟨⟨g,b⟩,rfl,hp⟩ := hh
  by_cases hk : (g,b) ∈ S
  · exact ⟨S,A,fun hc => A (g,b) hk y hf (by simpa only [hp,sub_self,abs_zero,zero_add])⟩
  refine ⟨insert (g,b) S,?_,fun hc => ?_⟩
  · intro j hj
    rw [card_insert_of_notMem hk]
    rcases mem_insert.mp hj with rfl|h
    · rw [hp]
      exact H
    exact (A j h).weaken (by simp) (Nat.le_succ _)
  rw [card_insert_of_notMem hk]
  exact H y hf (by simpa only [sub_self,abs_zero,zero_add])

variable (A : Y.Copies C)

include A

theorem prepend {n : ℕ} (hy : Y.onEdge e y) (hc : 0 ≤ c)
    (hh : c ≤ U → ∃ m ≤ n, Across C U y z m) :
    Exit Y C U z e (Y.pos e x) (|Y.pos e x-Y.pos e y|+c) (n+1) := by
  intro u hu hb
  have hd := abs_sub_le (Y.pos e u) (Y.pos e x) (Y.pos e y)
  obtain ⟨m,hm,h⟩ := hh (by linarith [abs_nonneg (Y.pos e u-Y.pos e y)])
  exact ⟨m+1,Nat.succ_le_succ hm,.segment e (A _ _ hu).1 (A _ _ hy).1
    (by rw [(A _ _ hu).2,(A _ _ hy).2]; linarith) h⟩

theorem compress (p : Y.Trip x z c) :
    x = z ∨ ∃ e S, Y.onEdge e x ∧ Book Y C U z S c ∧
      Exit Y C U z e (Y.pos e x) c (S.card+1) := by
  induction p with
  | stay => exact .inl rfl
  | @segment x y z c e hx hy p ih =>
    right
    have hc := p.nonneg
    rcases ih with rfl|⟨f,S,hf,hs,hh⟩
    · exact ⟨e,∅,hx,by simp [Book],A.prepend hy hc (fun _ => ⟨0,le_rfl,.stay _⟩)⟩
    by_cases he : f = e
    · subst f
      exact ⟨e,S,hx,hs.weaken (le_add_of_nonneg_left (abs_nonneg _)),hh.weaken le_rfl le_rfl⟩
    obtain ⟨B,hB,hr⟩ := record hs hh hf hy he
    exact ⟨e,B,hx,hB.weaken (le_add_of_nonneg_left (abs_nonneg _)),A.prepend hy hc hr⟩

theorem across [Fintype E] (p : Y.Trip x z c) (hc : c ≤ U) :
    ∃ m ≤ 2*Fintype.card E+1, Across C U x z m := by
  rcases A.compress (U := U) p with rfl|⟨e,S,hx,_,H⟩
  · exact ⟨0,by omega,.stay _⟩
  obtain ⟨m,hm,h⟩ := H x hx (by simpa only [sub_self,abs_zero,zero_add])
  have hs := card_le_univ S
  rw [Fintype.card_prod,Fintype.card_bool] at hs
  exact ⟨m,by omega,h⟩

end Copies
end KiwiLean.R412.Routing.Temporary
