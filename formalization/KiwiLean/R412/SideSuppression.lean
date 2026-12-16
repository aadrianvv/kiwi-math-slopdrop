import KiwiLean.R412.ChartParts

/-!
# R412: the side conditions propagate suppression between edge copies

For two distinct copies in one chart choose the side of the second
edge containing the first one. A large coarse gap forces at least
one of its two sites away from that side. The LP zero rules put the
corresponding first-edge site at an endpoint in its own pseudometric.
This also covers two copies with the same base edge name.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412
open Threshold

variable {X E : Type*} {D lam : ℝ} {n : E → ℕ}

namespace Threshold.Chain

variable {k : ℕ} (C : Chain X k D)

def endZero (x : X) := ∃ a : X, C.ended a ∧ pdist C.metric x a = 0

def fromSide (b : Bool) (x : X) :=
  if b then C.ρ x else C.ρ C.raw.right - C.ρ x

theorem side_nn (b : Bool) (x : X) : 0 ≤ C.fromSide b x := by
  cases b
  · exact sub_nonneg.mpr (C.bounds x).2
  · exact (C.bounds x).1

theorem far_side (b : Bool) {x y : X} (hg : 10000*D ≤ |C.ρ x-C.ρ y|) :
    10*D < C.fromSide b x ∨ 10*D < C.fromSide b y := by
  by_contra! h
  have he : |C.fromSide b x-C.fromSide b y| = |C.ρ x-C.ρ y| := by
    cases b
    · simp [fromSide,sub_sub_sub_cancel_left,abs_sub_comm]
    · rfl
  have hl := C.side_nn b x
  have hr := C.side_nn b y
  rw [← he] at hg
  rcases le_abs.mp hg with h'|h' <;> linarith [C.unit_pos]

theorem suppressed_of_zero {x y : X} (hl : 0 ≤ lam) (h : pdist C.metric x y ≤ lam)
    (hz : C.endZero x ∨ C.endZero y) : C.suppressed lam x := by
  left
  rcases hz with ⟨a,ha,he⟩|⟨a,ha,he⟩
  · exact ⟨a,ha,he.trans_le hl⟩
  · exact ⟨a,ha,by linarith [pdist_tri C.metric x y a]⟩

end Threshold.Chain

namespace Parts

variable (P : Parts X E) (C : ∀ e : E, Chain X (n e) D)

def remote (j : Fin P.n) :=
  10000*D ≤ |(C (P.edge j)).ρ (P.src j) - (C (P.edge j)).ρ (P.dst j)|

def sideZeros :=
  ∀ j k : Fin P.n, j ≠ k → ∃ b : Bool,
    (10*D < (C (P.edge k)).fromSide b (P.src k) → (C (P.edge j)).endZero (P.src j)) ∧
    (10*D < (C (P.edge k)).fromSide b (P.dst k) → (C (P.edge j)).endZero (P.dst j))

def auxiliaryZeros := ∀ j : Fin P.n, (C (P.edge j)).endZero (P.dst j)

/-- In comparing two charts with the same lifted start, each source
site of Q is already an endpoint or occurs in the start star of P. -/
def sharesStart (Q : Parts X E) :=
  ∀ j : Fin Q.n, (C (Q.edge j)).ended (Q.src j) ∨
    ∃ k : Fin P.n, Q.edge j = P.edge k ∧ Q.src j = P.src k

def blocked (aux : Prop) (lam : ℝ) :=
  P.cost (fun e => (C e).metric) ≤ lam ∧ (aux ∨ ∃ k, P.remote C k)

variable {P C} {aux : Prop}

theorem blocked.on_start (H : P.blocked C aux lam) (hl : 0 ≤ lam)
    (ha : aux → P.auxiliaryZeros C) (hz : P.sideZeros C) (j : Fin P.n) :
    (C (P.edge j)).suppressed lam (P.src j) := by
  have hc := (P.one_le_cost (fun e => (C e).metric) j).trans H.1
  rcases H.2 with he|⟨k,hk⟩
  · exact (C _).suppressed_of_zero hl hc (.inr (ha he j))
  by_cases hh : j = k
  · subst k
    exact .inr ⟨P.dst j,hk,hc⟩
  obtain ⟨b,hb,hb'⟩ := hz j k hh
  exact (C _).suppressed_of_zero hl hc (((C _).far_side b hk).imp hb hb')

theorem blocked.transfer {Q : Parts X E} (H : P.blocked C aux lam) (hl : 0 ≤ lam)
    (ha : aux → P.auxiliaryZeros C) (hz : P.sideZeros C) (hs : P.sharesStart C Q)
    (j : Fin Q.n) : (C (Q.edge j)).suppressed lam (Q.src j) := by
  rcases hs j with hj|⟨k,he,hx⟩
  · exact .inl ⟨_,hj,by rw [pdist_zero]; exact hl⟩
  rw [he,hx]
  exact H.on_start hl ha hz k

end Parts
end KiwiLean.R412
