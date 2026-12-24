import KiwiLean.R412.SearchTapeGeometryPrize
import KiwiLean.R412.SearchStaticJointOrdered

/-! A true winning guess occurs on the physical graph input itself.
False guesses and failed preflights are kept in the surrounding tape.
The returned positive record contains its real metadata and its real
signed coefficient rows, in the very slot that prints the winning Code. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter Stretch.Cone.Run Spread
variable {V E:Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
    (H:Diagram V E) (hh:H.Whole)
include hh in
theorem bare_winning_cell (n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected):
    let G:=sourceGraph n bits L
    let h:=100*(1+Fintype.card V+Fintype.card E)^2
    let o:=firstVertex n hn
    ∃p∈(bareCode H h n bits L len hn con).1,∃(imageV:PageMeta H p.1.1 p.1.2.1)(raw:List RawLine)(C:Code (Fin n) H),
      p.2=some (imageV,raw) ∧ wordsRead raw=C.rationalRows ∧
      program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange (inputOf o p.1)=some C ∧
      C.Wins (flatAdj bits) (2*price h*H.optimum G*Real.log (2*(n:ℝ))^31):=by
  intro G h o
  let : Nontrivial (Fin n):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  let run:=fun i:Input h (Fin n)=>program (H₀:=H) (flatAdj bits) o (List.finRange n) List.mem_finRange i
  obtain ⟨i,C,ok,win⟩:=fixed_host_winning_input hh (source_is_read n bits L) con o (List.finRange n) List.mem_finRange
  let deck:=(bareCode H h n bits L len hn con).1
  let see:=fun p:FieldPage (JointField H h) n=>(inputOf o p.1,p.2.map (fun v=>wordsRead v.2))
  have mem:i∈pages ((Executable.stock h).serial o (List.finRange n)):=
    pages_complete _ _ ((Executable.stock h).complete o _ List.mem_finRange _) _
  have full:deck.map see=(pages ((Executable.stock h).serial o (List.finRange n))).map (fun i=>(i,(run i).map Code.rationalRows)):=
    bareCode_original H h n bits L len hn con
  have P:(i,(run i).map Code.rationalRows)∈deck.map see := full.symm ▸ List.mem_map_of_mem mem
  obtain ⟨p,hp,S⟩:=List.mem_map.mp P
  have input:inputOf o p.1=i:=congrArg Prod.fst S
  have rhs:p.2.map (fun v=>wordsRead v.2)=(run i).map Code.rationalRows:=congrArg Prod.snd S
  change run i=some C at ok
  rw [ok,Option.map_some] at rhs
  obtain ⟨⟨imageV,raw⟩,present,rows⟩:=Option.map_eq_some_iff.mp rhs
  refine ⟨p,hp,imageV,raw,C,present,rows,?_,?_⟩
  · exact input.symm ▸ ok
  simpa only [Fintype.card_fin] using win
#print axioms bare_winning_cell
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
