import KiwiLean.R412.SearchTerminalPhysicalSharing
import KiwiLean.R412.SearchTerminalLocate

/-! Connect the measured candidate selection, with all rejected names
and junction ties, to the actual Accepted.candidate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact
open Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n v f j e l M m k : ℕ}

theorem terminalCandidate_read (Q : CutTape v f j) (z : Fin f→Fraction×ℕ) (tag : Bool×ℕ)
    (port : Fin e→Bool×ℕ) (base : Fin e) (reverse : Bool×ℕ)
    (shift nominal : Fraction×ℕ) (hc : ∀ i,CertifiedTape (Q.cost i).1)
    (hz : ∀ i,CertifiedTape (z i).1) (hs : CertifiedTape shift.1) (hn : CertifiedTape nominal.1) :
    (terminalCandidate Q z tag port base reverse shift nominal).1.map Fraction.read=
      if tag.1=true ∧ Q.mathCuts.owns Q.root Q.leaf Q.focus Q.aa Q.bb (fun i=>(z i).1.read)=true then
        let t:=Q.mathCuts.point Q.root Q.leaf Q.aa Q.bb (fun i=>(z i).1.read) (Q.u Q.focus)
        if (∃ i,(port i).1=true) → (port base).1=true ∧
          (if reverse.1 then -1 else 1)*(t-shift.1.read)=nominal.1.read then some t else none
      else none := by
  classical
  have P:=Q.point_spec hc z hz (Q.u Q.focus)
  have H:=terminalPort_read port base reverse (Q.point z (Q.u Q.focus)) shift nominal P.1 hs hn
  rw [P.2] at H
  unfold terminalCandidate
  dsimp only
  simp only [Bool.and_eq_true,Q.owns_read hc z hz,H]
  split <;> rename_i h
  · rcases h with ⟨hb,hp⟩
    rw [ite_eq_left hb,ite_eq_left hp]
    exact congrArg some P.2
  · by_cases hb:tag.1=true ∧ Q.mathCuts.owns Q.root Q.leaf Q.focus Q.aa Q.bb (fun i=>(z i).1.read)=true
    · simp [hb,show ¬((∃ i,(port i).1=true) → _) from fun hp=>h ⟨hb,hp⟩]
    · simp [hb]

#print axioms terminalCandidate_read
end KiwiLean.R412.BitWork
