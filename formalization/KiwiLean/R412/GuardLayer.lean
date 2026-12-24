import KiwiLean.R412.GuardMetric
import KiwiLean.R412.ClockRunFull
import KiwiLean.R412.GuardTape

/-!
# R412: the guards on the profile/inner and carrier partition calls

Two separate tests are required: the new table used for the last
partition depends on the colors of the current level. Invalid input
is a terminal rejection, not a random failure. The pathwise equality
theorem rules out either kind of terminal rejection on a modeled
prefix, including all outcomes in which a padded partition is missed.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace KiwiLean.R412.Bump.Exact
open Shifts.Exact PrivateGrid

variable {X J I : Type*} [Fintype X] [DecidableEq X] [Fintype J] {M N m j T : ℕ}

namespace Layer

def validQ (Q : Layer X J) := decide
  (metricOK Q.previous = true ∧ metricOK Q.profile = true ∧ ∀ t, metricOK (Q.path t) = true)

omit [DecidableEq X] in
lemma validQ_iff (Q : Layer X J) : Q.validQ = true ↔ ∃ L, Q.Models L := by
  rw [validQ,decide_eq_true_iff]
  constructor
  · rintro ⟨hp,hq,ht⟩
    obtain ⟨P,hP⟩ := (metricOK_iff _).mp hp
    obtain ⟨A,hA⟩ := (metricOK_iff _).mp hq
    choose D hD using fun t => (metricOK_iff _).mp (ht t)
    exact ⟨⟨Q.carriers,Q.blocked,P,A,D⟩,rfl,rfl,hP,hA,hD⟩
  rintro ⟨L,hL⟩
  exact ⟨hL.previous.metricOK,hL.profile.metricOK,fun t => (hL.path t).metricOK⟩

end Layer

namespace Kit

variable (Q : Kit X I M N m) (hm : 0 < M) (S : Stage X M) (j : ℕ)

def allow := decide ((∀ x, x ∈ Q.vertices) ∧ 0 < Q.v j ∧ 0 < Q.u j ∧ (Q.atLevel S j).validQ = true)

def conclude (c : Colors X (Cell X M) M) (w : Tape X M T) : Guarded (Stage X M) :=
  if metricOK (Q.table S j c) then (Q.finish hm S j c w).map some else some none

def guarded (w : Deal X M T) : Guarded (Stage X M) :=
  if Q.allow S j then
    (Q.colors hm S j w.1).bind (fun c => Q.conclude hm S j c w.2)
  else some none

variable {Q S j} {C : Clock X I M N m}

theorem Models.guarded_step (H : Q.Models C) (hi : C.Input)
    (hs : S.Good C j) (hj : j ≤ N) (w : Deal X M T) :
    Q.guarded hm S j w = (Q.step hm S j w).map some := by
  obtain ⟨W,_,_,ht⟩ := hs
  have hv : 0 < Q.v j := by
    have hh := (hi.scales hj).width_pos
    rw [← H.v_eq hj] at hh
    exact_mod_cast hh
  have hu : 0 < Q.u j := by
    have hh := (hi.scales hj).small_pos
    rw [← H.u_eq hj] at hh
    exact_mod_cast hh
  have ha : Q.allow S j = true := by
    rw [allow,decide_eq_true_iff]
    exact ⟨H.cover,hv,hu,(Layer.validQ_iff _).mpr ⟨_,H.atLevel_eq ht hj⟩⟩
  rw [guarded,ite_eq_left ha,step]
  cases Q.colors hm S j w.1 with
  | none => rfl
  | some c =>
    change Q.conclude hm S j c w.2 = _
    rw [conclude,ite_eq_left (H.table_eq ht hj c).metricOK]
    rfl

#print axioms Models.guarded_step
end Kit
end KiwiLean.R412.Bump.Exact
