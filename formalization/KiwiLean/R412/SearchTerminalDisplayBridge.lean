import KiwiLean.R412.SearchTerminalDisplay
import KiwiLean.R412.SearchTerminalPhysicalLocate

/-! First matching candidate and actual temporary display. Every
junction uses its nominal port score, whereas nonjunctions use the
chosen name even when querying a different base edge. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact
open scoped Classical
variable {n a e M m l k : ℕ}

theorem locateSpec_exact (s : Accepted (Fin n) (Fin e) M m l k)
    (port : Fin e→Fin n→Bool) (name : Fin a→Name (Fin n) (Fin e))
    (x : Fin n) (r : List (Fin a)) :
    locateSpec (s.candidate port name x) r=s.locate port name x r := by
  induction r with
  | nil=>rfl
  | cons j r ih=>
    rw [locateSpec,Accepted.locate]
    cases s.candidate port name x j
    · exact ih
    · rfl

theorem terminalLocate_exact (s : Accepted (Fin n) (Fin e) M m l k)
    (port : Fin e→Fin n→Bool) (name : Fin a→Name (Fin n) (Fin e))
    (x : Fin n) (r : List (Fin a)) (candidate : Fin a→Option Fraction×ℕ)
    (h : ∀ i,(candidate i).1.map Fraction.read=s.candidate port name x i) :
    (terminalLocate candidate r).1.map (fun p=>(p.1,p.2.read))=s.locate port name x r :=
  (terminalLocate_read candidate _ h r).trans (locateSpec_exact s port name x r)

theorem terminalDisplay_exact (s : Accepted (Fin n) (Fin e) M m l k)
    (ports : Fin e→Fin n→Bool) (name : Fin a→Name (Fin n) (Fin e))
    (r : List (Fin a)) (x : Fin n) (i : Fin e)
    (port : Fin e→Bool×ℕ) (loc : Option (Fin a×Fraction)×ℕ)
    (base : Fin a→Fin e) (reverse : Fin a→Bool×ℕ) (shift : Fin a→Fraction×ℕ)
    (nominal : Fin e→Fraction×ℕ)
    (hs : ∀ j,CertifiedTape (shift j).1) (hn : ∀ j,CertifiedTape (nominal j).1)
    (hl : ∀ j q,loc.1=some (j,q)→CertifiedTape q)
    (rp : ∀ i,(port i).1=ports i x)
    (rl : loc.1.map (fun p=>(p.1,p.2.read))=s.locate ports name x r)
    (rb : ∀ j,base j=(name j).base (name j).g)
    (rr : ∀ j,(reverse j).1=(name j).reverse (name j).g)
    (rs : ∀ j,(shift j).1.read=(name j).shift s.report.S (name j).g)
    (rn : ∀ i,(nominal i).1.read=s.report.S.amp*s.report.S.score i x) :
    CertifiedTape (terminalDisplayRow port loc base reverse shift nominal i).1.2 ∧
    ((terminalDisplayRow port loc base reverse shift nominal i).1.1,
     (terminalDisplayRow port loc base reverse shift nominal i).1.2.read)=
      ((s.display ports name r).onEdge i x,(s.display ports name r).pos i x) := by
  obtain ⟨H,E⟩:=terminalDisplayRow_read port loc base reverse shift nominal i hs hn hl
  refine ⟨H,E.trans ?_⟩
  simp only [rp,rn,rl,rb,rr,rs,Accepted.display,Name.global,Name.sign]
  split
  · rfl
  · cases s.locate ports name x r
    · rfl
    · rfl

#print axioms terminalLocate_exact
#print axioms terminalDisplay_exact
end KiwiLean.R412.BitWork
