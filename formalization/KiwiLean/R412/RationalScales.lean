import KiwiLean.R412.RationalClock

/-! # R412: rational scale formulas and the full next-distance table -/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Exact.Kit
open Threshold Shifts.Exact

variable {X I : Type*} {M N m : ℕ} (Q : Kit X I M N m)

def α (M : ℕ) : ℚ := 1/(100*M)
def lamQ := α M/(100000*Q.b)
def θ := Q.lamQ/(1000*Q.b^2*M)
def v (h : ℕ) := Q.s h*Q.lamQ/(1000*Q.b^2)
def u (h : ℕ) := Q.v h/(100*M)
def cap := 100*(Q.K*(100000000*(M:ℚ))^12)/Q.θ

variable [Fintype X] [DecidableEq X]

def delta (T : Tower X M) (h : ℕ) (previous : X → X → ℚ) (c : Colors X (Cell X M) M) :=
  (Q.layer T h previous).dist c Q.labels T.fallback Q.θ Q.cap (Q.s h)

variable {Q} {C : Clock X I M N m} {W : History X M} {h : ℕ} {a : X → X → ℚ}

omit [Fintype X] [DecidableEq X] in
lemma α_eq (M : ℕ) : (α M:ℝ) = Parameters.alpha M := by simp [α,Parameters.alpha]

omit [Fintype X] [DecidableEq X] in
lemma Models.lam_eq (H : Q.Models C) : (Q.lamQ:ℝ) = Parameters.lam M C.b := by
  simp [lamQ,α_eq,H.b,Parameters.lam]

omit [Fintype X] [DecidableEq X] in
lemma Models.theta_eq (H : Q.Models C) : (Q.θ:ℝ) = Parameters.theta M C.b := by
  simp [θ,H.lam_eq,H.b,Parameters.theta]

omit [Fintype X] [DecidableEq X] in
lemma Models.v_eq (H : Q.Models C) (hh : h ≤ N) : (Q.v h:ℝ) = C.v h := by
  simp [v,H.s h hh,H.lam_eq,H.b,Clock.v,Parameters.width,clockV]

omit [Fintype X] [DecidableEq X] in
lemma Models.u_eq (H : Q.Models C) (hh : h ≤ N) : (Q.u h:ℝ) = C.u h := by
  simp [u,H.v_eq hh,Clock.v,Clock.u,Parameters.small]

omit [Fintype X] [DecidableEq X] in
lemma Models.cap_eq (H : Q.Models C) :
    (Q.cap:ℝ) = 100*(C.K*Parameters.radix M)/Parameters.theta M C.b := by
  simp [cap,H.K,H.theta_eq,Parameters.radix]

theorem Models.delta_eq (H : Q.Models C) (ht : W.tower.SelfNamed)
    (hh : h ≤ N) (ha : Scores a (W.previous h)) :
    Scores (Q.delta W.tower h a (W.colors h)) (C.delta W h) := by
  have he := Layer.Models.metric_eq (W.colors h) W.tower.fallback Q.θ Q.cap (Q.s h)
    (H.layer_eq ht hh ha) H.labels
  rw [H.theta_eq,H.cap_eq,H.s h hh] at he
  exact he

#print axioms Models.delta_eq
end KiwiLean.R412.Bump.Exact.Kit
