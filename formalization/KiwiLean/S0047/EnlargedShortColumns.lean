import KiwiLean.S0047.BalancedArmTransferCore
import KiwiLean.S0047.EnlargedShortCapacity
import KiwiLean.S0047.StaircaseCyclicInduction

/-! Classify the complete part of the arbitrary-height enlarged case whose
two short arms can be removed entirely from columns of heights 1 through 4.
The two long columns are untouched, so the residual is regular at every
staircase width (in particular the exceptional hook is never an assumption).
The checkable room condition is quantitative and involves no Specht ranks. -/
namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl KiwiLean.S0047.ShortCapacity
noncomputable section

def stock (μ:YoungDiagram):Stock:=⟨μ.rowLen 0-μ.rowLen 1,μ.rowLen 1-μ.rowLen 2,
   μ.rowLen 2-μ.rowLen 3,μ.rowLen 3-μ.rowLen 4⟩
def packet (w:Stock):YoungDiagram:=four w.a w.b w.c w.d
def core (μ:YoungDiagram):YoungDiagram:=colTruncate μ (μ.rowLen 4)

lemma split_core (μ:YoungDiagram) : hAdd (core μ) (packet (stock μ))=μ:=by
  apply eq_of_rows;intro i;rw [hAdd_row,core,colTruncate_rowLen,packet,four_row,val]
  dsimp only [stock]
  have h0:=μ.rowLen_anti 0 1 (by decide);have h1:=μ.rowLen_anti 1 2 (by decide)
  have h2:=μ.rowLen_anti 2 3 (by decide);have h3:=μ.rowLen_anti 3 4 (by decide)
  by_cases e : 4 ≤ i
  · have hi:=μ.rowLen_anti 4 i e;split_ifs <;>omega
  · have hi:i≤3:=by omega
    interval_cases i <;>simp <;>omega

lemma packet_add (p q:Stock) : hAdd (packet p) (packet q)=packet (p.add q) :=four_add _ _ _ _ _ _ _ _
lemma packet_size (p:Stock) : (packet p).card=p.area:=four_card _ _ _ _

lemma recollect (A B C D:YoungDiagram) : hAdd (hAdd (hAdd A B) C) D=hAdd A (hAdd (hAdd B C) D) :=by
  apply eq_of_rows;intro i;simp only [hAdd_row];omega

/-- All sufficiently short-column-rich targets with at least two columns
longer than four. Uniform in actual nontriangular degree. The only hypothesis
on rank is the regular triangular theorem, not the enlarged family itself. -/
theorem short_columns_from_regular (seeds:ShortArmSeeds) {m r:ℕ} (hm:4≤m) (R:Cut.CyclicRegularLevel m)
    (μ:YoungDiagram) (deg:μ.card=(enlarged m (r/2) (1+r%2) hm (by omega)).card)
    (tall:2≤μ.rowLen 4) (room:(stock μ).Room r) :
    Both (enlarged m (r/2) (1+r%2) hm (by omega)) μ :=by
  obtain ⟨q,t,z,split,sq,st,pq,pt⟩:=Stock.twin_packets (stock μ) r room
  let τ:=hAdd (core μ) (packet z)
  have assembly:hAdd (hAdd τ (packet q)) (packet t)=μ:=by
    rw [show τ=hAdd (core μ) (packet z) from rfl,recollect,packet_add,packet_add,split,split_core]
  have qsize:(packet q).card=r:=(packet_size q).trans sq
  have tsize:(packet t).card=r:=(packet_size t).trans st
  have τsize:τ.card=(staircase m).card:=by
    have H:=congrArg YoungDiagram.card assembly;rw [hAdd_card,hAdd_card,qsize,tsize] at H
    rw [enlarged_card] at deg;omega
  have corner (i:ℕ) (I:i≤4):2≤τ.rowLen i:=by
    have M:=μ.rowLen_anti i 4 I;change 2≤(hAdd (core μ) _).rowLen i
    rw [hAdd_row,core,colTruncate_rowLen];omega
  have G:Cut.RegularCyclicShape m τ:=⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by have:=corner 2 (by decide);omega),
    YoungDiagram.mem_iff_lt_rowLen.mpr (by have:=corner 0 (by decide);omega),
    Or.inl (YoungDiagram.mem_iff_lt_rowLen.mpr (by have:=corner 1 (by decide);omega))⟩
  let V:=canonicalTableau τ τsize
  have T:Both (staircase m) τ:=by
    intro p;obtain ⟨f,nz⟩:=R τ G V p
    exact Occurs.from_one (stairTableau m) V (signedMultiplicity_of_cyclic V p f nz)
  have good (w:Stock) (x:w.area=r) (p:r%2=1∨w.EvenParts):
      SomeSign (armShape (r/2) (1+r%2)) (packet w) :=by
    have N:size w.a w.b w.c w.d=r:=x
    have P:=admissible_good_of seeds w.a w.b w.c w.d (p.imp_left (fun h=>N.symm ▸ h))
    change SomeSign (balance (size w.a w.b w.c w.d)) (packet w) at P
    rwa [actual_arm_eq,←N]
  have F:=enlarged_arm_transfer hm (show 1≤1+r%2 by omega) T (good q sq pq) (good t st pt)
  rwa [assembly] at F

#print axioms short_columns_from_regular
end
end KiwiLean.S0047.Shape.ArmPacket
