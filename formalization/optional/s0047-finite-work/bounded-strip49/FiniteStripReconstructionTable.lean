import KiwiLean.S0047.Middle27StripAll
/-! For every prescribed finite source in degrees 16--64, a strictly earlier
source fits by whole-row and whole-column deletions. The finite table
records the donor and both actual lists of row lengths; no signs are
inferred merely by transposing an output label. -/
namespace KiwiLean.S0047.FiniteCore
def stripIndex (a:Fin 49):Fin 55:=⟨a.val+6,by omega⟩
def stripData (a:Fin 49):ℕ×List ℕ×List ℕ×List ℕ:=
  [
    (4,[1],[1],[6,4,2,2,1]),
    (5,[1],[1],[6,4,3,2,1]),
    (6,[1],[1],[7,4,2,2,1,1]),
    (5,[2],[2],[6,5,3,2,1]),
    (6,[2],[2],[7,5,2,2,1,1]),
    (9,[1],[1],[7,5,3,2,2,1]),
    (5,[3],[4],[6,5,4,2,1]),
    (7,[1],[5],[7,4,3,2,1,1]),
    (12,[1],[1],[7,5,4,4,2,1]),
    (13,[1],[1],[8,5,4,3,2,1,1]),
    (12,[2],[2],[7,6,4,4,2,1]),
    (13,[2],[2],[8,6,4,3,2,1,1]),
    (12,[3],[3],[7,6,5,4,2,1]),
    (13,[3],[3],[8,6,5,3,2,1,1]),
    (18,[1],[1],[8,6,5,4,3,2,1]),
    (19,[1],[1],[9,6,5,3,3,2,1,1]),
    (20,[1],[1],[9,6,5,4,3,2,1,1]),
    (19,[2],[2],[9,7,5,3,3,2,1,1]),
    (20,[2],[2],[9,7,5,4,3,2,1,1]),
    (23,[1],[1],[10,7,5,3,3,2,2,1,1]),
    (20,[3],[3],[9,7,6,4,3,2,1,1]),
    (21,[3],[3],[10,7,6,3,3,2,1,1,1]),
    (20,[1],[7],[9,6,5,4,3,2,1,1]),
    (20,[4],[5],[9,7,6,5,3,2,1,1]),
    (28,[1],[1],[10,7,6,5,4,3,2,1,1]),
    (29,[1],[1],[10,7,6,5,5,3,2,1,1]),
    (28,[2],[2],[10,8,6,5,4,3,2,1,1]),
    (29,[2],[2],[10,8,6,5,5,3,2,1,1]),
    (32,[1],[1],[11,8,6,5,4,3,2,2,1,1]),
    (29,[3],[3],[10,8,7,5,5,3,2,1,1]),
    (30,[3],[3],[11,8,7,5,4,3,2,1,1,1]),
    (29,[4],[4],[10,8,7,6,5,3,2,1,1]),
    (32,[3],[3],[11,9,7,5,4,3,2,2,1,1]),
    (37,[1],[1],[11,8,7,6,5,4,3,2,1,1]),
    (32,[4],[4],[11,9,7,6,4,3,2,2,1,1]),
    (37,[2],[2],[11,9,7,6,5,4,3,2,1,1]),
    (40,[1],[1],[12,9,7,6,4,4,3,2,2,1,1]),
    (41,[1],[1],[12,9,7,6,5,4,3,2,2,1,1]),
    (36,[4],[4],[12,9,8,6,4,3,3,2,1,1,1]),
    (39,[3],[3],[12,9,8,6,5,4,3,2,1,1,1]),
    (40,[3],[3],[12,10,8,6,4,4,3,2,2,1,1]),
    (41,[3],[3],[12,10,8,6,5,4,3,2,2,1,1]),
    (46,[1],[1],[13,10,8,6,4,4,3,3,2,2,1,1]),
    (41,[4],[4],[12,10,8,7,5,4,3,2,2,1,1]),
    (39,[5],[6],[12,9,8,7,6,4,3,2,1,1,1]),
    (41,[2],[8],[12,10,7,6,5,4,3,2,2,1,1]),
    (41,[5],[6],[12,10,8,7,6,4,3,2,2,1,1]),
    (51,[1],[1],[13,10,8,7,6,5,4,3,2,2,1,1]),
    (52,[1],[1],[13,10,8,7,6,6,4,3,2,2,1,1])
  ][a.val]!
def stripDonor (a:Fin 49):Fin 55:=⟨(stripData a).1%55,Nat.mod_lt _ (by decide)⟩
def stripGap (a:Fin 49):ℕ:=(stripData a).2.1.sum+(stripData a).2.2.1.sum
def StripOK (a:Fin 49):Prop:=
  let b:=stripDonor a;let c:=(stripData a).2.1;let d:=(stripData a).2.2.1;let mid:=(stripData a).2.2.2;
  b.val<(stripIndex a).val ∧ 0<c.sum ∧ 0<d.sum ∧
  b.val+10+stripGap a=(stripIndex a).val+10 ∧
  ConjugateTable (finiteSourceRows b++c) mid ∧ (mid++d).Perm (finiteSourceRows (stripIndex a))
instance (a:Fin 49):Decidable (StripOK a):=by unfold StripOK;infer_instance
def stripTableOK:Bool:= (List.range 49).all fun j=>decide (StripOK ⟨j%49,Nat.mod_lt _ (by decide)⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem strip_checked:stripTableOK=true:=by
  change StripAudit.stripTableOK=true
  exact StripAudit.bounded_table
theorem strip_data_ok (a:Fin 49):StripOK a:=by
  have B:=List.all_eq_true.mp strip_checked a.val (List.mem_range.mpr a.isLt)
  have E:(⟨a.val%49,Nat.mod_lt _ (by decide)⟩:Fin 49)=a:=Fin.ext (Nat.mod_eq_of_lt a.isLt)
  change decide (StripOK ⟨a.val%49,Nat.mod_lt _ (by decide)⟩)=true at B
  exact E ▸ of_decide_eq_true B
#print axioms strip_data_ok
end KiwiLean.S0047.FiniteCore
