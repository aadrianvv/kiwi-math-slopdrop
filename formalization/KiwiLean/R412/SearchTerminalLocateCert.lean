import KiwiLean.R412.SearchTerminalLocate

/-! Compact word certification follows the actual first-match
selector, not an arbitrary admissible witness. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation.Exact
variable {n a e v f j : ℕ}

theorem terminalCandidate_cert (Q : CutTape v f j) (z : Fin f→Fraction×ℕ) (tag : Bool×ℕ)
    (port : Fin e→Bool×ℕ) (base : Fin e) (reverse : Bool×ℕ)
    (shift nominal : Fraction×ℕ) (hc : ∀ i,CertifiedTape (Q.cost i).1)
    (hz : ∀ i,CertifiedTape (z i).1) (q : Fraction)
    (h : (terminalCandidate Q z tag port base reverse shift nominal).1=some q) : CertifiedTape q := by
  have P:=Q.point_spec hc z hz (Q.u Q.focus)
  unfold terminalCandidate at h
  dsimp only at h
  split at h
  · obtain rfl:=Option.some.inj h
    exact P.1
  · contradiction

theorem terminalLocate_cert (candidate : Fin a→Option Fraction×ℕ) (r : List (Fin a))
    (hc : ∀ i q,(candidate i).1=some q→CertifiedTape q)
    (i : Fin a) (q : Fraction) (h : (terminalLocate candidate r).1=some (i,q)) :
    CertifiedTape q := by
  induction r with
  | nil=>contradiction
  | cons j r ih=>
    rw [terminalLocate] at h
    cases H:(candidate j).1 with
    | none=>exact ih (by simpa only [H] using h)
    | some p=>
      simp only [H,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩:=h
      exact hc j p H

#print axioms terminalLocate_cert
end KiwiLean.R412.BitWork
