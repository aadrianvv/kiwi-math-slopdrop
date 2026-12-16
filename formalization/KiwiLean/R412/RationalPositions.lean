import KiwiLean.R412.RationalRound

/-!
# R412: the executable tie-breaking rule

Use the first eligible name, in the supplied finite catalogue
order, satisfying the port check. This check is needed only at
vertices lying on an actual junction. The chosen label and local
position determine the global coordinate by an affine map.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Perturbation.Exact

variable {X A E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {l M m k : ℕ}

def Name.global (P : Name X E) (S : Signals X E) (t : ℚ) :=
  P.sign P.g * (t - P.shift S P.g)

def Name.incident (P : Name X E) (S : Signals X E) (port : E → X → Bool) (x : X) (t : ℚ) :=
  (∃ e, port e x = true) → port (P.base P.g) x = true ∧
    P.global S t = S.amp*S.score (P.base P.g) x

namespace Accepted

variable (s : Accepted X E M m l k) (port : E → X → Bool) (name : A → Name X E) (x : X)

def candidate (a : A) :=
  let P := name a
  (P.classify s.report.S s.report.d s.colors s.grid x).bind fun t =>
    if (∃ e, port e x = true) → port (P.base P.g) x = true ∧
      P.global s.report.S t = s.report.S.amp*s.report.S.score (P.base P.g) x
    then some t else none

def locate : List A → Option (A × ℚ)
  | [] => none
  | a::r =>
    match s.candidate port name x a with
    | some t => some (a,t)
    | none => locate r

lemma candidate_iff (a : A) (t : ℚ) :
    s.candidate port name x a = some t ↔
      (name a).classify s.report.S s.report.d s.colors s.grid x = some t ∧
      (name a).incident s.report.S port x t := by
  rw [candidate]
  simp only [Option.bind_eq_some_iff,Name.incident]
  constructor
  · rintro ⟨y,hy,he⟩
    split at he
    next ht =>
      obtain rfl := Option.some.inj he
      exact ⟨hy,ht⟩
    contradiction
  rintro ⟨hy,ht⟩
  exact ⟨_,hy,ite_eq_left ht⟩

lemma locate_sound {r : List A} {a : A} {t : ℚ}
    (h : s.locate port name x r = some (a,t)) : s.candidate port name x a = some t := by
  induction r with
  | nil => contradiction
  | cons b r ih =>
    rw [locate] at h
    cases hb : s.candidate port name x b with
    | none => exact ih (by simpa only [hb] using h)
    | some u =>
      rw [hb] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hb

lemma locate_complete {r : List A} {a : A} {t : ℚ} (ha : a ∈ r)
    (h : s.candidate port name x a = some t) :
    ∃ b u, s.locate port name x r = some (b,u) := by
  induction r with
  | nil => contradiction
  | cons b r ih =>
    rw [locate]
    cases hb : s.candidate port name x b with
    | some u => exact ⟨b,u,rfl⟩
    | none =>
      rcases List.mem_cons.mp ha with rfl|ha
      · exact (by rw [hb] at h; contradiction)
      exact ih ha

#print axioms locate_sound
#print axioms locate_complete
end Accepted
end KiwiLean.R412.Perturbation.Exact
