import KiwiLean.S0047.FiniteEvenCoreGeometry
namespace KiwiLean.S0047.FiniteCore
def triLayout (a:Fin 23):ℕ×ℕ×List ℕ×List ℕ×List ℕ:=
  [
    (28,8,[1],[1],[9,7,6,5,4,3,2,1]),
    (30,8,[1,1],[1,1],[10,7,6,5,4,3,2,1]),
    (32,8,[2,1],[2,1],[10,8,6,5,4,3,2,1]),
    (34,8,[2,1,1],[2,1,1],[11,8,6,5,4,3,2,1]),
    (36,8,[3,1,1],[3,1,1],[11,8,7,5,4,3,2,1]),
    (37,9,[1],[1],[10,8,7,6,5,4,3,2,1]),
    (38,8,[3,2,1],[3,2,1],[11,9,7,5,4,3,2,1]),
    (39,9,[1,1],[1,1],[11,8,7,6,5,4,3,2,1]),
    (40,8,[4,2,1],[4,2,1],[11,9,7,6,4,3,2,1]),
    (41,9,[2,1],[2,1],[11,9,7,6,5,4,3,2,1]),
    (42,8,[4,2,1,1],[4,2,1,1],[12,9,7,6,4,3,2,1]),
    (43,9,[2,1,1],[2,1,1],[12,9,7,6,5,4,3,2,1]),
    (44,8,[4,3,1,1],[4,3,1,1],[12,9,8,6,4,3,2,1]),
    (45,9,[3,1,1],[3,1,1],[12,9,8,6,5,4,3,2,1]),
    (46,8,[4,3,2,1],[4,3,2,1],[12,10,8,6,4,3,2,1]),
    (47,9,[3,2,1],[3,2,1],[12,10,8,6,5,4,3,2,1]),
    (48,8,[4,3,2,1,1],[4,3,2,1,1],[13,10,8,6,4,3,2,1]),
    (49,9,[4,2,1],[4,2,1],[12,10,8,7,5,4,3,2,1]),
    (50,9,[5,1,1],[6,1,1],[12,9,8,7,6,4,3,2,1]),
    (51,10,[2,1],[2,1],[12,10,8,7,6,5,4,3,2,1]),
    (52,9,[5,2,1],[6,2,1],[12,10,8,7,6,4,3,2,1]),
    (53,10,[2,1,1],[2,1,1],[13,10,8,7,6,5,4,3,2,1]),
    (54,9,[5,2,1,1],[6,2,1,1],[13,10,8,7,6,4,3,2,1])
  ][a.val]!
def triIndex (a:Fin 23):Fin 55:=⟨(triLayout a).1%55,Nat.mod_lt _ (by decide)⟩
def triRank (a:Fin 23):ℕ:=(triLayout a).2.1
def triLeft (a:Fin 23):List ℕ:=(triLayout a).2.2.1
def triRight (a:Fin 23):List ℕ:=(triLayout a).2.2.2.1
def triMiddle (a:Fin 23):List ℕ:=(triLayout a).2.2.2.2
def triRows (m:ℕ):List ℕ:=(List.range m).reverse.map (·+1)
def triGap (a:Fin 23):ℕ:=(triLeft a).sum+(triRight a).sum
def TriOK (a:Fin 23):Prop:=
  let m:=triRank a;let u:=triRows m;let c:=triLeft a;let d:=triRight a;let mid:=triMiddle a
  8≤m ∧ 0<c.sum ∧ 0<d.sum ∧ m*(m+1)/2+triGap a=(triIndex a).val+10 ∧
  ConjugateTable (u++c) mid ∧ (mid++d).Perm (finiteSourceRows (triIndex a)) ∧
  ∀i:Fin (u.sum+m+1),u.countP (fun n=>decide (i.val<n))=m-i.val
instance (a:Fin 23):Decidable (TriOK a):=by unfold TriOK;infer_instance
def triAll:Bool:=(List.range 23).all (fun i=>decide (TriOK ⟨i%23,Nat.mod_lt _ (by decide)⟩))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem tri_all:triAll=true:=by decide +kernel
theorem tri_ok (a:Fin 23):TriOK a:=by
  have B:=List.all_eq_true.mp tri_all a.val (List.mem_range.mpr a.isLt)
  have E:(⟨a.val%23,Nat.mod_lt _ (by decide)⟩:Fin 23)=a:=Fin.ext (Nat.mod_eq_of_lt a.isLt)
  change decide (TriOK ⟨a.val%23,Nat.mod_lt _ (by decide)⟩)=true at B
  exact E ▸ of_decide_eq_true B
#print axioms tri_ok
end KiwiLean.S0047.FiniteCore
