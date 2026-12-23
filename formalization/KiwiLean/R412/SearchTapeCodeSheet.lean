import KiwiLean.R412.SearchTapeSquareBank
import KiwiLean.R412.SearchTapeSheetReads

/-! All inputs to one adaptive page are obtained from the same unstructured
uniform bit string in its actual page order. The inverse bijection below
is used only to compare laws; the execution uses `receiveSheet` and scans
its finite words, including shared shift offsets. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 210000
noncomputable section
namespace KiwiLean.R412.BitWork
open Routing Adaptive
variable {V Y E:Type} {H:Diagram Y E} (C:Code V H)
   (xs:List C.X) (es:List C.E) (Xall:∀x,x∈xs) (Eall:∀e,e∈es)
   (nx:xs.length=Fintype.card C.X) (ne:es.length=Fintype.card C.E)
def rollCode:CoinField C.words≃C.Tape:=(flatCode C xs es Xall Eall nx ne).symm.trans (codesEquiv C)
def codeSheet (bits:Word):=
  (receiveSheet xs es (outer C.m (cutBound C.N (Fintype.card C.X))) (4096*C.j) C.N C.l C.w C.steps (2*(C.l+4)) bits).1.1
theorem codeSheet_words (ex:C.X→C.X→Bool×ℕ) (ee:C.E→C.E→Bool×ℕ)
    (Xok:∀x y,(ex x y).1=true↔x=y) (Eok:∀a b,(ee a b).1=true↔a=b) (b:CoinField C.words):
    let u:=rollCode C xs es Xall Eall nx ne b
    let sh:=codeSheet C xs es (List.ofFn b)
    (∀j i a z d x,value (sh.clockWord ex (j,i,some a,z,d,x)).1=(((u.1 j) i).1 a z d x).val) ∧
    (∀j i z d x,value (sh.clockWord ex (j,i,none,z,d,x)).1=(((u.1 j) i).2 z d x).val) ∧
    (∀j z d x,value (sh.paintWord ex (j,z,d,x)).1=(u.2.1 j z d x).val) ∧
    (∀a,value (sh.slotWord ex ee C.w a).1=(u.2.2 a).val):=by
  intro u sh
  let e:=flatCode C xs es Xall Eall nx ne
  let raw:=e.symm b
  have B:List.ofFn b=serializeSupply xs es raw:=(congrArg List.ofFn (e.apply_symm_apply b)).symm.trans
    (flatCode_forward C xs es Xall Eall nx ne raw)
  have S:=sheetWords_read xs es Xall Eall ex ee Xok Eok raw []
  simp only [List.append_nil,←B] at S
  exact ⟨fun j i a z d x=>congrArg value (S.1 (j,i,some a,z,d,x)),
    fun j i z d x=>congrArg value (S.1 (j,i,none,z,d,x)),
    fun j z d x=>congrArg value (S.2.1 (j,z,d,x)),
    fun a=>congrArg value (S.2.2 a)⟩
include Xall Eall nx ne in
theorem codeSheet_lengths (bits:CoinField C.words):
    let u:=codeSheet C xs es (List.ofFn bits)
    u.clock.length=clockAddressCount xs.length (outer C.m (cutBound C.N (Fintype.card C.X))) (4096*C.j) C.N C.steps ∧
      u.paint.length=paintAddressCount xs.length C.l (4096*C.j) (2*(C.l+4)) ∧ u.slot.length=slotAddressCount xs.length es.length C.l (4096*C.j):=by
  let e:=flatCode C xs es Xall Eall nx ne
  let raw:=e.symm bits
  have B:List.ofFn bits=serializeSupply xs es raw:=(congrArg List.ofFn (e.apply_symm_apply bits)).symm.trans (flatCode_forward _ _ _ _ _ _ _ _)
  have P:=receiveSheet_spec xs es raw []
  simp only [List.append_nil,←B] at P
  dsimp only [codeSheet];rw [P]
  simpa only [List.length_map] using supplyCounts xs es (outer C.m (cutBound C.N (Fintype.card C.X))) (4096*C.j) C.N C.l C.steps (2*(C.l+4))
#print axioms codeSheet_words
#print axioms codeSheet_lengths
end KiwiLean.R412.BitWork
