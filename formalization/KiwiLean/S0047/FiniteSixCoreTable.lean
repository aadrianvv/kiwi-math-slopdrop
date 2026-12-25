import KiwiLean.S0047.FiniteSources
/-! A bounded, kernel-reduced row histogram on the 55 specified witnesses,
independent of any character calculation. -/
namespace KiwiLean.S0047.FiniteCore

def sixRemainder (u:List ℕ):List ℕ:=((u.erase 3).erase 2).erase 1

def sixIndex (i:Fin 55):Prop:=27≤ i.val+10 ∨ (15≤ i.val+10 ∧ (i.val+10)%2=1)
instance (i:Fin 55):Decidable (sixIndex i):=by unfold sixIndex;infer_instance

def CoreData (i:Fin 55):Prop:=
  let a:=finiteSourceRows i;let v:=sixRemainder a
  ([3,2,1]++v).Perm a ∧ 0<v.sum ∧ v.sum+6=i.val+10 ∧
  ∀s∈v,0<s ∧ 2*(s*v.count s)≤v.sum+1
instance (i:Fin 55):Decidable (CoreData i):=by unfold CoreData;infer_instance
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2600000 in
theorem six_table:∀i:Fin 55,sixIndex i→CoreData i:=by decide +kernel
#print axioms six_table
end KiwiLean.S0047.FiniteCore
