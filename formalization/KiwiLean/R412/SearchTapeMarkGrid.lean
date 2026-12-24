import KiwiLean.R412.SearchTapeBreakpoints

/-! Exact label-to-endpoint transfer plus uniform bit cost for forming the
comparison mesh, including coincident lo/hi and malformed cutoffs. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Threshold
variable {I : Type}

structure MarkInputs (rows : List (I×MarkRecord)) (D : Marking I ℚ) : Prop where
  once : (rows.map Prod.fst).Nodup
  labels : ∀i,i∈rows.map Prod.fst ↔ i∈D.labels
  records : ∀p∈rows,p.2.ok ∧ p.2.lo.read=D.lo p.1 ∧ p.2.hi.read=D.hi p.1 ∧ p.2.mass.read=D.mass p.1

theorem MarkInputs.endset {rows : List (I×MarkRecord)} {D : Marking I ℚ} (H : MarkInputs rows D) (q : ℚ) :
    q∈(endpoints (rows.map Prod.snd)).1.map Fraction.read ↔
      (∃i∈D.labels,D.lo i=q) ∨ ∃i∈D.labels,D.hi i=q := by
  rw [(endpoints_spec _).1,List.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨p,hp,u⟩:=List.mem_flatMap.mp hz
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hp
    have mem : r.1∈D.labels := (H.labels _).mp (List.mem_map.mpr ⟨r,hr,rfl⟩)
    have h:=H.records r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with e|e
    · exact Or.inl ⟨_,mem,e ▸ h.2.1.symm⟩
    exact Or.inr ⟨_,mem,e ▸ h.2.2.1.symm⟩
  rintro (⟨i,hi,eq⟩|⟨i,hi,eq⟩)
  · obtain ⟨r,hr,e⟩:=List.mem_map.mp ((H.labels i).mpr hi)
    exact ⟨r.2.lo,List.mem_flatMap.mpr ⟨r.2,List.mem_map.mpr ⟨_,hr,rfl⟩,List.mem_cons_self⟩,
      (H.records r hr).2.1.trans ((congrArg D.lo e).trans eq)⟩
  obtain ⟨r,hr,e⟩:=List.mem_map.mp ((H.labels i).mpr hi)
  exact ⟨r.2.hi,List.mem_flatMap.mpr ⟨r.2,List.mem_map.mpr ⟨_,hr,rfl⟩,by simp⟩,
    (H.records r hr).2.2.1.trans ((congrArg D.hi e).trans eq)⟩

theorem endpoints_prop (l : List MarkRecord) (P : Fraction→Prop) (H : ∀p∈l,P p.lo ∧ P p.hi) :
    ∀z∈(endpoints l).1,P z := by
  intro z hz;rw [(endpoints_spec _).1,List.mem_flatMap] at hz
  obtain ⟨p,hp,e⟩:=hz;simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  exact e.elim (fun h=>h ▸ (H p hp).1) (fun h=>h ▸ (H p hp).2)

theorem betweenQ_read {a b x : Fraction} (av:a.valid) (bv:b.valid) (xv:x.valid) :
    (betweenQ a b x).1=true ↔ a.read≤x.read ∧ x.read≤b.read := by
  change ((leQ a x).1&&(leQ x b).1)=true ↔ _
  rw [Bool.and_eq_true,leQ_read av xv,leQ_read xv bv]

theorem mesh_read {rows : List (I×MarkRecord)} {D : Marking I ℚ} (H : MarkInputs rows D) {a b : Fraction}
    (av:a.valid) (bv:b.valid) :
    let v:=(markGrid a b (rows.map Prod.snd)).1.map Fraction.read
    v.Nodup ∧ ∀q,q∈v ↔ q∈D.grid a.read b.read := by
  classical
  intro v
  let l:=rows.map Prod.snd;let e:=(endpoints l).1;let f:=(filterWire (betweenQ a b) e).1
  have E (z) (hz:z∈e) : z.valid := endpoints_prop l Fraction.valid (by
    intro w hw;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hw;exact ⟨(H.records p hp).1.1,(H.records p hp).1.2.1⟩) _ hz
  have F : ∀z∈f,z.valid := by
    intro z hz;rw [show f=e.filter _ from filterWire_eq ..,List.mem_filter] at hz;exact E z hz.1
  have U:=uniqueQ_reads (b::f) (fun z hz=>(List.mem_cons.mp hz).elim (fun k=>k ▸ bv) (F z))
  refine ⟨U.1,?_⟩
  intro q;change q∈(uniqueQ (b::f)).1.map Fraction.read ↔ _
  rw [U.2,List.map_cons,List.mem_cons,Marking.grid,Finset.mem_insert,Finset.mem_filter,Finset.mem_union,
    Finset.mem_image,Finset.mem_image]
  apply or_congr_right
  rw [←H.endset,show f=e.filter _ from filterWire_eq ..]
  constructor
  · intro h;obtain ⟨z,zu,rfl⟩:=List.mem_map.mp h;obtain ⟨ze,C⟩:=List.mem_filter.mp zu
    exact ⟨List.mem_map.mpr ⟨z,ze,rfl⟩,(betweenQ_read av bv (E _ ze)).mp C⟩
  rintro ⟨A,C⟩;obtain ⟨z,ze,rfl⟩:=List.mem_map.mp A
  exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨ze,(betweenQ_read av bv (E _ ze)).mpr C⟩,rfl⟩

def meshCap (L w : ℕ) := (1+4*L)+(1+2*L*(2*compareFee w+6))+uniqueBill (2*L+1) w+4

theorem mesh_fee (l : List MarkRecord) {a b : Fraction} {w : ℕ} (aW:a.width≤w) (bW:b.width≤w)
    (F:∀p∈l,p.fits w) :
    (markGrid a b l).2≤meshCap l.length w ∧ (markGrid a b l).1.length≤2*l.length+1 := by
  let e:=endpoints l;let f:=filterWire (betweenQ a b) e.1
  have Z (z) (hz:z∈e.1) : z.width≤w := endpoints_prop l (fun x=>x.width≤w) (fun x hx=>⟨(F x hx).1,(F x hx).2.1⟩) _ hz
  have K (z) (hz:z∈e.1) : (betweenQ a b z).2≤2*compareFee w+3 := by
    have V:=leQ_work a z aW (Z z hz);have T:=leQ_work z b (Z z hz) bW
    change (leQ a z).2+(leQ z b).2+3≤_;unfold compareFee;omega
  have E:=endpoints_spec l;have el : e.1.length=2*l.length:=E.2.1;have ec : e.2=1+4*l.length:=E.2.2
  have fe : f.1=e.1.filter _ := filterWire_eq ..
  have fw:=filterWire_fee (betweenQ a b) e.1 _ K;rw [el,show 2*compareFee w+3+3=2*compareFee w+6 by omega] at fw
  have L : (b::f.1).length≤2*l.length+1 := by rw [List.length_cons,fe,←el];exact Nat.succ_le_succ (List.length_filter_le ..)
  have W (u) (hu:u∈b::f.1) : u.width≤w := by
    rcases List.mem_cons.mp hu with H|H
    · exact H ▸ bW
    rw [fe,List.mem_filter] at H;exact Z u H.1
  have U:=(uniqueQ_fee (b::f.1) _ _ L W).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ L) 1)
  have U' : (uniqueQ (b::f.1)).2≤uniqueBill (2*l.length+1) w := U
  change f.2≤_ at fw
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ec.le fw) U') 4,(uniqueQ_length _).trans L⟩

#print axioms mesh_read
#print axioms mesh_fee
end KiwiLean.R412.BitWork
