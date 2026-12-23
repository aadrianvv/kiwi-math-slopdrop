import KiwiLean.R412.SearchForestSerialTape
import KiwiLean.R412.RationalRows
/-! Construction of an actual ordered compound-name alphabet, including
the intermediate empty fibres. A full record-copy allowance is paid on top
of each tag, pair, ordinal and list operation. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter
variable {A C:Type} {B:A→Type}
abbrev NameList (A:Type) := List A×ℕ
def nameLoad (p:NameList A) := p.1.length+p.2
def nameBound (w k:ℕ) := (w+16)^k
theorem nameBound_dom {w i j u v:ℕ} (h:u≤nameBound w i) (t:v≤nameBound w j) :
    200*(u+1)*(v+1)*(w+3)≤nameBound w (i+j+4) := by
  let q:=w+16
  have P:0<q^i:=pow_pos (by dsimp [q];omega) _
  have S:0<q^j:=pow_pos (by dsimp [q];omega) _
  have U:u+1≤2*q^i:=by change u≤q^i at h;omega
  have V:v+1≤2*q^j:=by change v≤q^j at t;omega
  have D:800≤q^3:=(by exact (show 800≤16^3 by decide).trans (Nat.pow_le_pow_left (by dsimp [q];omega) 3))
  have C:800*(w+3)≤q^4:=by rw [show 4=3+1 by decide,pow_succ];apply Nat.mul_le_mul D;dsimp [q];omega
  calc _ ≤ 200*(2*q^i)*(2*q^j)*(w+3) := by gcongr
       _ = (q^i*q^j)*(800*(w+3)) := by ring
       _ ≤ (q^i*q^j)*q^4 := Nat.mul_le_mul_left _ C
       _ = _ := by unfold nameBound;rw [pow_add,pow_add]
def taggedNames (f:A→C) (w:ℕ) (p:NameList A) : NameList C :=
  let v:=mapRecords f p.1;(v.1,p.2+v.2*(w+3)+2)
theorem tagged_val (f:A→C) (w:ℕ) (p:NameList A) : (taggedNames f w p).1=p.1.map f:=mapRecords_val ..
theorem tagged_cost (f:A→C) (w:ℕ) (p:NameList A) :
    (taggedNames f w p).2≤nameLoad p+(4*nameLoad p+1)*(w+3)+2 := by
  have H:p.1.length≤nameLoad p:=Nat.le_add_right ..;have V:p.2≤nameLoad p:=Nat.le_add_left ..
  simp only [taggedNames,mapRecords_cost];gcongr
def branchNames {B:Type} (w:ℕ) (p:NameList A) (q:NameList B) : NameList (A⊕B) :=
  let u:=taggedNames Sum.inl w p;let v:=taggedNames Sum.inr w q
  (u.1++v.1,u.2+v.2+2*u.1.length*(w+3)+4)
theorem branch_val {B:Type} (w:ℕ) (p:NameList A) (q:NameList B) :
    (branchNames w p q).1=p.1.map Sum.inl++q.1.map Sum.inr:=by simp only [branchNames,tagged_val]
theorem branch_bound {B:Type} (w:ℕ) (p:NameList A) (q:NameList B) (i j:ℕ)
    (H:nameLoad p≤nameBound w i) (V:nameLoad q≤nameBound w j) :
    nameLoad (branchNames w p q)≤nameBound w (i+j+4) := by
  apply le_trans _ (nameBound_dom H V)
  have L:p.1.length≤nameLoad p:=Nat.le_add_right ..;have R:q.1.length≤nameLoad q:=Nat.le_add_right ..
  have K:=tagged_cost (@Sum.inl A B) w p;have M:=tagged_cost (@Sum.inr A B) w q
  simp only [nameLoad,branchNames,tagged_val,List.length_append,List.length_map] at ⊢
  change _≤200*(nameLoad p+1)*(nameLoad q+1)*(w+3)
  calc _ ≤ (nameLoad p+nameLoad q)+((nameLoad p+(4*nameLoad p+1)*(w+3)+2)+(nameLoad q+(4*nameLoad q+1)*(w+3)+2)+2*nameLoad p*(w+3)+4) := by gcongr
       _ ≤ _ := by nlinarith only [Nat.zero_le (nameLoad p*nameLoad q),Nat.zero_le (nameLoad p*nameLoad q*w),Nat.zero_le (nameLoad p*w),Nat.zero_le (nameLoad q*w)]
def nestedNames (w:ℕ) (f:(a:A)→B a→C) (p:NameList A) (b:(a:A)→NameList (B a)) : NameList C :=
  let v:=emitBlocks (fun a=>taggedNames (f a) w (b a)) p.1
  (v.1,p.2+v.2+2*v.1.length*(w+3)+4)
theorem nested_val (w:ℕ) (f:(a:A)→B a→C) (p:NameList A) (b:(a:A)→NameList (B a)) :
    (nestedNames w f p b).1=p.1.flatMap (fun a=>(b a).1.map (f a)) := by
  simp only [nestedNames,emitBlocks_val,tagged_val]
theorem nested_bound (w:ℕ) (f:(a:A)→B a→C) (p:NameList A) (b:(a:A)→NameList (B a)) (i j:ℕ)
    (H:nameLoad p≤nameBound w i) (V:∀a,nameLoad (b a)≤nameBound w j) :
    nameLoad (nestedNames w f p b)≤nameBound w (i+j+4) := by
  let v:=nameBound w j;let u:=nameLoad p
  let k:=v+(4*v+1)*(w+3)+2
  have S (a:A) : (taggedNames (f a) w (b a)).1.length≤v := by
    rw [tagged_val,List.length_map];exact (Nat.le_add_right ..).trans (V a)
  have F (a:A) : (taggedNames (f a) w (b a)).2≤k := by
    apply (tagged_cost ..).trans;dsimp [k];gcongr <;> exact V a
  let z:=emitBlocks (fun a=>taggedNames (f a) w (b a)) p.1
  have L:p.1.length≤u:=Nat.le_add_right ..;have C:p.2≤u:=Nat.le_add_left ..
  have K:z.2≤1+u*(k+2*v+4):=(emitBlocks_cost _ _ k v (fun a _=>⟨F a,S a⟩)).trans (by gcongr)
  have G:z.1.length≤u*v:=(emitBlocks_size _ p.1 v (fun a _=>S a)).trans (by gcongr)
  apply le_trans _ (nameBound_dom H (show v≤nameBound w j from le_rfl))
  change z.1.length+(p.2+z.2+2*z.1.length*(w+3)+4)≤200*(u+1)*(v+1)*(w+3)
  calc _ ≤ u*v+(u+(1+u*(k+2*v+4))+2*(u*v)*(w+3)+4) := by gcongr
       _ ≤ _ := by dsimp [k];nlinarith only [Nat.zero_le (u*v),Nat.zero_le (u*v*w),Nat.zero_le (u*w),Nat.zero_le (v*w)]
#print axioms branch_bound
#print axioms nested_bound
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

