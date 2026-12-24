import KiwiLean.R412.SearchStaticNameLoops
/-! All ordered LP alphabets use the finite name constructors below. A
uniform base-case capacity, not a chosen equivalence with a finite ordinal,
controls the work of producing the literal list and its bit-address tags. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive ForestMeter
class ReadyNames (w:ℕ) (A:Type) (P:Printed A) (k:outParam ℕ) where
  run : NameList A
  eq_names : run.1=P.names
  fee : nameLoad run≤nameBound w k
class RangeWithin (w n:ℕ) where
  word : ℕ×ℕ
  hit : word.1=n
  fee : word.2≤w
  le : n≤w
def ordinalNames {n:ℕ} (r:ℕ×ℕ) (e:r.1=n) (w:ℕ) : NameList (Fin n) :=
  let v:=physicalRange r.1;let q:=mapRecords (Fin.cast e) v.1
  (q.1,r.2+v.2*(w+3)+q.2*(w+3)+4)
theorem ordinalNames_val {n:ℕ} (r:ℕ×ℕ) (e:r.1=n) (w:ℕ) :
    (ordinalNames r e w).1=List.finRange n := by
  cases e;simp only [ordinalNames,mapRecords_val,physicalRange_val,Fin.cast_refl,List.map_id_fun,id_eq]

variable {w i j:ℕ} {A B:Type} {P:Printed A} {Q:Printed B}
def readyList (w:ℕ) (A:Type) [P:Printed A] {k:ℕ} [u:ReadyNames w A P k] : NameList A := u.run
theorem readyList_val (w:ℕ) (A:Type) [P:Printed A] {k:ℕ} [u:ReadyNames w A P k] : (readyList w A).1=Printed.list A := u.eq_names
theorem readyList_work (w:ℕ) (A:Type) [P:Printed A] {k:ℕ} [u:ReadyNames w A P k] : nameLoad (readyList w A)≤nameBound w k := u.fee
instance (w:ℕ) : ReadyNames w Unit inferInstance 2 where
  run:=([()],w+3)
  eq_names:=rfl
  fee:=by change 1+(w+3)≤(w+16)^2;nlinarith [Nat.zero_le (w*w)]
instance (w n:ℕ) [h:RangeWithin w n] : ReadyNames w (Fin n) inferInstance 4 where
  run:=ordinalNames h.word h.hit w
  eq_names:=ordinalNames_val ..
  fee:=by
    simp only [nameLoad,ordinalNames_val,List.length_finRange]
    change n+(h.word.2+(physicalRange h.word.1).2*(w+3)+(mapRecords (Fin.cast h.hit) _).2*(w+3)+4)≤(w+16)^4
    rw [mapRecords_cost,physicalRange_val,List.length_finRange]
    have hn:=h.le;have hf:=h.fee;have hL:h.word.1≤w:=h.hit.le.trans hn
    have Z:=physicalRange_cost h.word.1
    calc _ ≤ w+(w+8*(w+1)^2*(w+3)+(4*w+1)*(w+3)+4) := by gcongr;exact Z.trans (by gcongr)
         _ ≤ _ := by nlinarith only [Nat.zero_le (w^3),Nat.zero_le (w^4),Nat.zero_le (w^2)]
instance [a:ReadyNames w A P i] [b:ReadyNames w B Q j] :
    ReadyNames w (A⊕B) (Printed.sumOrder P Q) (i+j+4) where
  run:=branchNames w a.run b.run
  eq_names:=by rw [branch_val,a.eq_names,b.eq_names];rfl
  fee:=branch_bound w _ _ i j a.fee b.fee
instance [a:ReadyNames w A P i] [b:ReadyNames w B Q j] :
    ReadyNames w (A×B) (Printed.pairOrder P Q) (i+j+4) where
  run:=nestedNames w Prod.mk a.run (fun _=>b.run)
  eq_names:=by rw [nested_val,a.eq_names,b.eq_names];rfl
  fee:=nested_bound w _ _ _ i j a.fee (fun _=>b.fee)
instance {F:A→Type} {p:∀x,Printed (F x)} [a:ReadyNames w A P i] [b:∀x,ReadyNames w (F x) (p x) j] :
    ReadyNames w (Sigma F) (Printed.sigmaOrder P p) (i+j+4) where
  run:=nestedNames w Sigma.mk a.run (fun x=>(b x).run)
  eq_names:=by rw [nested_val,a.eq_names];simp only [(b _).eq_names];rfl
  fee:=nested_bound w _ _ _ i j a.fee (fun x=>(b x).fee)
instance [P:Printed A] [a:ReadyNames w A P i] :
    ReadyNames w (Option A) inferInstance (i+0+4) where
  run:=let v:=taggedNames some w a.run;(none::v.1,v.2+w+4)
  eq_names:=by simp only [tagged_val,a.eq_names];rfl
  fee:=by
    apply le_trans _ (nameBound_dom a.fee (show 0≤nameBound w 0 from Nat.zero_le _))
    let l:=nameLoad a.run
    have H:=tagged_cost some w a.run
    have L:a.run.1.length≤l:=Nat.le_add_right ..
    change (none::(taggedNames some w a.run).1).length+((taggedNames some w a.run).2+w+4)≤200*(l+1)*(0+1)*(w+3)
    rw [List.length_cons,tagged_val,List.length_map]
    calc _ ≤ l+1+(l+(4*l+1)*(w+3)+2+w+4) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (l*w)]
#print axioms readyList_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

