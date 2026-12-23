import KiwiLean.R412.SearchTerminalLocate
import KiwiLean.R412.RationalTemporary

/-! The terminal coordinate/edge display uses the selected name only at
nonjunctions. The actual all-port check and nominal junction score
are preserved, including mismatched edge queries and failed names. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation.Exact
variable {n e a : ℕ}

def terminalDisplayRow (port : Fin e→Bool×ℕ) (loc : Option (Fin a×Fraction)×ℕ)
    (base : Fin a→Fin e) (reverse : Fin a→Bool×ℕ) (shift : Fin a→Fraction×ℕ)
    (nominal : Fin e→Fraction×ℕ) (i : Fin e) : (Bool×Fraction)×ℕ :=
  let p:=anyQ port (List.finRange e)
  if p.1 then
    let b:=port i
    let q:=nominal i
    ((b.1,q.1),p.2+b.2+q.2+2)
  else
    match loc.1 with
    | none=>((false,zeroTape),p.2+loc.2+2)
    | some (j,t)=>
      let g:=terminalGlobal (reverse j) (t,1) (shift j)
      ((decide (base j=i),g.1),p.2+loc.2+g.2+e+3)

theorem terminalDisplayRow_read (port : Fin e→Bool×ℕ) (loc : Option (Fin a×Fraction)×ℕ)
    (base : Fin a→Fin e) (reverse : Fin a→Bool×ℕ) (shift : Fin a→Fraction×ℕ)
    (nominal : Fin e→Fraction×ℕ) (i : Fin e)
    (hs : ∀ j,CertifiedTape (shift j).1) (hn : ∀ i,CertifiedTape (nominal i).1)
    (hl : ∀ j t,loc.1=some (j,t)→CertifiedTape t) :
    CertifiedTape (terminalDisplayRow port loc base reverse shift nominal i).1.2 ∧
    ((terminalDisplayRow port loc base reverse shift nominal i).1.1,
     (terminalDisplayRow port loc base reverse shift nominal i).1.2.read)=
    (if ∃ j,(port j).1=true then ((port i).1,(nominal i).1.read)
      else match loc.1.map (fun p=>(p.1,p.2.read)) with
       | none=>(false,0)
       | some (j,t)=>(decide (base j=i),(if (reverse j).1 then -1 else 1)*(t-(shift j).1.read))) := by
  classical
  have E : (anyQ port (List.finRange e)).1=true ↔ ∃ j,(port j).1=true := by simp [anyQ_true]
  unfold terminalDisplayRow
  dsimp only
  split
  · next h=>rw [ite_eq_left (E.mp h)];exact ⟨hn i,rfl⟩
  · next h=>rw [ite_eq_right (fun H=>h (E.mpr H))]
      cases hloc:loc.1 with
      | none=>simp [hloc,zeroTape_ok.1,show CertifiedTape zeroTape from certified_bits 0]
      | some p=>
        obtain ⟨j,t⟩:=p
        have H:=terminalGlobal_spec (reverse j) (t,1) (shift j) (hl j t hloc) (hs j)
        simp only [hloc,Option.map_some]
        exact ⟨H.1,by rw [H.2]⟩

#print axioms terminalDisplayRow_read
end KiwiLean.R412.BitWork
