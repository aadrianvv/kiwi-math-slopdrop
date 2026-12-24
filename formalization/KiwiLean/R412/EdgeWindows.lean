import KiwiLean.R412.ThreeWindows

/-!
# R412 §8: why there are only three windows

Only endpoint incidence is used. Even when the temporary edge lengths
include zeros, a path leaving a specified edge must first travel to
one of its ends. There is also the possibility of staying on the edge
all the way to the fixed comparison point. No unique shortest path,
host tree or positive lower bound on edge lengths is needed.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Routing
open Finset Tuples

variable {X E : Type*}

structure Temporary (X E : Type*) where
  onEdge : E → X → Prop
  pos : E → X → ℝ
  length : E → ℝ
  shared : ∀ e f x, e ≠ f → onEdge e x → onEdge f x →
    pos e x = 0 ∨ pos e x = length e

namespace Temporary

inductive Trip (H : Temporary X E) : X → X → ℝ → Prop
  | stay (x) : Trip H x x 0
  | segment {x y z c} (e : E) (hx : H.onEdge e x) (hy : H.onEdge e y)
      (rest : Trip H y z c) : Trip H x z (|H.pos e x - H.pos e y|+c)

def centers (H : Temporary X E) (e : E) (x : X) : Fin 3 → ℝ
  | 0 => 0
  | 1 => H.length e
  | 2 => H.pos e x

variable {H : Temporary X E} {x y z : X} {e : E} {c t : ℝ}

theorem Trip.nonneg (h : H.Trip x y c) : 0 ≤ c := by
  induction h with
  | stay => exact le_rfl
  | segment _ _ _ _ ih => exact add_nonneg (abs_nonneg _) ih

theorem Trip.append (h : H.Trip x y c) (h' : H.Trip y z t) : H.Trip x z (c+t) := by
  induction h with
  | stay => simpa
  | segment f hx hy _ ih =>
    rw [add_assoc]
    exact .segment f hx hy (ih h')

theorem Trip.exits (h : H.Trip x y c) (hx : H.onEdge e x) :
    ∃ j, |H.pos e x - H.centers e y j| ≤ c := by
  induction h with
  | stay x => exact ⟨2,by simp [centers]⟩
  | @segment x u y c f hf hu h ih =>
    by_cases he : e = f
    · subst f
      obtain ⟨j,hj⟩ := ih hu
      exact ⟨j,(abs_sub_le _ _ _).trans (add_le_add le_rfl hj)⟩
    have hn := add_nonneg (abs_nonneg (H.pos f x-H.pos f u)) h.nonneg
    rcases H.shared e f x he hx hf with hh|hh
    · exact ⟨0,by simpa [centers,hh] using hn⟩
    · exact ⟨1,by simpa [centers,hh] using hn⟩

/-- Combine (13) with the fixed position of one member of the bin. -/
theorem Trip.in_window (h : H.Trip x y c) (hx : H.onEdge e x)
    {f : E} (hy : H.onEdge f y) (hz : H.onEdge f z)
    {U r L : ℝ} {M : ℕ} (hU : 0 ≤ U) (hr : 1 ≤ r)
    (hL : c ≤ L*r) (hbin : |H.pos f y - H.pos f z| ≤ 4*U)
    (hM : L + 4*U ≤ M) :
    window (H.pos e) (H.centers e z) r M x := by
  have hh := h.append (.segment f hy hz (.stay _))
  obtain ⟨j,hj⟩ := hh.exits hx
  refine ⟨j,hj.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ r),
    mul_le_mul_of_nonneg_left hr hU]

variable {I A Ω : Type*} [Fintype X] [Fintype I] [Nonempty I] [Fintype A] [DecidableEq X]
    {w : A → X → ℝ} {R : A → Ω → X → X → Prop} {σ : Ω} {B : ℝ}
    {G : SimpleGraph X} {o : X} {S : Finset X} {U L : ℝ} {M : ℕ}

/-- From successful weighted sampling and (13) for the actual ancestors
to an order on this bin, with an explicit constant. -/
theorem bin_order (H : Temporary X E) (tickets : A → X → Finset I) (anc bad : I → Finset X)
    (hg : G.Connected) (hF : ∀ i, Forest G o (anc i) S)
    (hB : 0 ≤ B) (hw : ∀ a x, ((tickets a x).card : ℝ) ≤ Fintype.card I * w a x)
    (hσ : ¬overload w R B σ)
    (edge : A → E) (radius : A → ℝ) (hr : ∀ a, 1 ≤ radius a)
    (active : A → X → Prop) (ha : ∀ a x, active a x → H.onEdge (edge a) x)
    (hR : ∀ a x y, active a x → active a y →
      ⌊H.pos (edge a) x/radius a⌋ = ⌊H.pos (edge a) y/radius a⌋ → R a σ x y)
    (f : E) (z : X) (hz : H.onEdge f z)
    (hbin : ∀ y ∈ S, H.onEdge f y ∧ |H.pos f y - H.pos f z| ≤ 4*U)
    (hanc : ∀ i x, x ∈ anc i → x ∈ bad i ∨ ∃ a, i ∈ tickets a x ∧ active a x ∧
      ∃ y ∈ S, ∃ c, H.Trip x y c ∧ c ≤ L*radius a)
    (hU : 0 ≤ U) (hM : L + 4*U ≤ M)
    {P : ℝ} (hb : ∑ i, ((bad i).card : ℝ) ≤ Fintype.card I * P) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
      variation G l ≤ 4*(P + Fintype.card A * ((3*(2*M+1) : ℕ):ℝ) * B) := by
  refine order_from_windows tickets anc bad hg hF hB hw hσ
    (fun a => H.pos (edge a)) (fun a => H.centers (edge a) z) radius
    (fun a => lt_of_lt_of_le zero_lt_one (hr a)) active hR ?_ hb
  intro i x hx
  rcases hanc i x hx with hh|⟨a,ht,hx,y,hy,c,hc,hL⟩
  · exact .inl hh
  exact .inr ⟨a,ht,hx,hc.in_window (ha a x hx) (hbin y hy).1 hz hU (hr a) hL (hbin y hy).2 hM⟩

end Temporary
end KiwiLean.R412.Routing
