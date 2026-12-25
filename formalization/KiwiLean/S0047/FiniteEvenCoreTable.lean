import KiwiLean.S0047.FiniteEvenCoreGeometry
import KiwiLean.S0047.FiniteSixCoreTable
/-! Six explicit two-step layouts, not an enumeration of character tables or partitions. -/
namespace KiwiLean.S0047.FiniteCore
def coreRows (a:Fin 6):List ℕ:=if a.val=2 then [4,2,1,1] else [3,2,1]
def coreColumns (i:Fin 6) : List ℕ := [[3,2,1],[4,2,1,1],[4,2,2],[3,2,1],[4,2,1,1],[3,2,1]][i.val]!
def coreTail (i:Fin 6) : List ℕ := [[2,1,1],[2,1,1],[2,1,1],[5,4,1],[5,4,1],[7,4,2,1]][i.val]!
def coreMiddle (i:Fin 6) : List ℕ := [[6,4,2],[7,4,2,1],[7,5,2,2],[6,4,2],[7,4,2,1],[6,4,2]][i.val]!

def evenIndex (a:Fin 6):Fin 55:=⟨6+2*a.val,by omega⟩
def CorePacket (z:List ℕ):Prop:= (∀k∈z,0<k) ∧ 0<z.sum ∧ ∀k∈z,2*(k*z.count k)≤z.sum+1
instance (z:List ℕ):Decidable (CorePacket z):=by unfold CorePacket;infer_instance

def EvenData (a:Fin 6):Prop:=
  let u:=coreRows a;let c:=coreColumns a;let d:=coreTail a;let mid:=coreMiddle a
  ConjugateTable (u++c) mid ∧ (mid++d).Perm (finiteSourceRows (evenIndex a)) ∧
  CorePacket c ∧ CorePacket d ∧ u.sum+c.sum+d.sum=(evenIndex a).val+10
instance (a:Fin 6):Decidable (EvenData a):=by unfold EvenData;infer_instance

def baseIndex (a:Fin 6) (j:ℕ):ℕ:=if a.val=2 then min j 4 else 3
def firstIndex (a:Fin 6) (j:ℕ):ℕ:=min (j-baseIndex a j) ((coreColumns a).sum/2)
def lastIndex (a:Fin 6) (j:ℕ):ℕ:=j-baseIndex a j-firstIndex a j
def FitsData (a:Fin 6) (j:ℕ):Prop:=
  let s:=baseIndex a j;let x:=firstIndex a j;let y:=lastIndex a j
  (if a.val=2 then s=3 ∨ s=4 else s=3) ∧ 2*s≤(coreRows a).sum ∧
    2*x≤(coreColumns a).sum ∧ 2*y≤(coreTail a).sum ∧ s+x+y=j
instance (a:Fin 6) (j:ℕ):Decidable (FitsData a j):=by unfold FitsData;infer_instance

theorem six_even_layouts:∀a:Fin 6,EvenData a:=by decide +kernel
theorem six_even_fits:∀a:Fin 6,∀j:Fin 14,3≤j.val→2*j.val≤(evenIndex a).val+10→FitsData a j.val:=by decide +kernel
theorem six_cover:∀i:Fin 55,15≤ i.val+10→¬sixIndex i→∃a:Fin 6,evenIndex a=i:=by decide +kernel
#print axioms six_even_layouts
end KiwiLean.S0047.FiniteCore
