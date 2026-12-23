import KiwiLean.R412.SearchTapePatchWire

/-! Charges for each actual filter/read/colour lookup in both fence and
complement walls. Taking an extremum selects an existing operand, so
word width does not grow with the number of vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
variable {X:Type}

def wallBill (n w k:ℕ) := (1+n*(k+3))+extentCap n w (k+1)+cmpCap w+6

theorem screenedWall_fee (xs:List X) (pred:X→Bool×ℕ) (f:X→Fraction×ℕ) (cap:Fraction)
    (w k:ℕ) (sw:cap.valid ∧ cap.width≤w) (P:∀x∈xs,(pred x).2≤k)
    (F:∀x∈xs,(f x).1.valid ∧ (f x).1.width≤w ∧ (f x).2≤k) :
    (screenedWall xs pred f cap).1.valid ∧ (screenedWall xs pred f cap).1.width≤w ∧
    (screenedWall xs pred f cap).2≤wallBill xs.length w k := by
  let l:=filterWire pred xs
  have K (x) (hx:x∈l.1) := F x (List.mem_filter.mp (filterWire_eq pred xs ▸ hx)).1
  let z:=extreme false (fun _=>(cap,1)) f l.1
  have Z:z.1.valid ∧ z.1.width≤w := extreme_holds false _ _ l.1 (fun q=>q.valid ∧ q.width≤w) sw
    (fun x hx=>⟨(K x hx).1,(K x hx).1,(K x hx).2.1⟩)
  have length:l.1.length≤xs.length := by rw [show l.1=xs.filter _ from filterWire_eq ..];exact List.length_filter_le ..
  have H:=extreme_work false (fun _=>(cap,1)) f l.1 w (k+1) (by omega)
    (fun x hx=>⟨(K x hx).1,(K x hx).2.1,(K x hx).2.2.trans (Nat.le_succ _)⟩)
  have zc:z.2≤extentCap xs.length w (k+1) := H.trans (by unfold extentCap;gcongr)
  have L:=filterWire_fee pred xs k P
  have A:=(select_cost sw.2 Z.2).1
  have O: (lowQ cap z.1).1=cap ∨ (lowQ cap z.1).1=z.1:=(lowQ_read sw.1 Z.1).2
  have V:(lowQ cap z.1).1.valid ∧ (lowQ cap z.1).1.width≤w := O.elim (fun h=>h.symm ▸ sw) (fun h=>h.symm ▸ Z)
  refine ⟨V.1,V.2,?_⟩
  change l.2+(z.2+(lowQ cap z.1).2+3)+3≤_
  change l.2≤_ at L
  unfold wallBill;omega

structure PatchPorts.Limits (p:PatchPorts X) (w k:ℕ) : Prop where
  eq:∀x y,(p.eq x y).2≤k
  carrier:∀x,(p.carrier x).2≤k
  region:∀x,(p.region x).2≤k
  blocked:∀x,(p.blocked x).2≤k
  colour:∀x,(p.colour x).2≤k
  metric:∀x y,(p.metric x y).1.valid ∧ (p.metric x y).1.width≤w ∧ (p.metric x y).2≤k
  old:∀x y,(p.old x y).1.valid ∧ (p.old x y).1.width≤w ∧ (p.old x y).2≤k
  profile:∀x y,(p.profile x y).1.valid ∧ (p.profile x y).1.width≤w ∧ (p.profile x y).2≤k

def fenceFee (k:ℕ):=5*k+9
def ownFee (n w k:ℕ):=k+wallBill n w (fenceFee k)+3
theorem PatchPorts.Limits.rawClock_fee {p:PatchPorts X} {w k} (H:p.Limits w k) (xs:List X) (θ:Fraction)
    (V:θ.valid ∧ θ.width≤w) (j x:X) :
    (p.rawClock xs θ j x).1.valid ∧ (p.rawClock xs θ j x).1.width≤w ∧
    (p.rawClock xs θ j x).2≤wallBill xs.length w (fenceFee k) := by
  have F (u) : (p.fence j u).2≤fenceFee k := by
    change ((p.carrier u).2+(p.region u).2+3)+((p.colour u).2+(p.eq (p.colour u).1 j).2+(p.blocked u).2+3)+3≤_
    have a:=H.carrier u;have b:=H.region u;have c:=H.colour u;have d:=H.eq (p.colour u).1 j;have e:=H.blocked u
    unfold fenceFee;omega
  exact screenedWall_fee xs (p.fence j) (p.metric x) θ w _ V (fun u _=>F u)
    (fun u _=>⟨(H.metric x u).1,(H.metric x u).2.1,(H.metric x u).2.2.trans (by unfold fenceFee;omega)⟩)

theorem PatchPorts.Limits.ownClock_fee {p:PatchPorts X} {w k} (H:p.Limits w k) (xs:List X) (θ:Fraction)
    (V:θ.valid ∧ θ.width≤w) (x:X) :
    (p.ownClock xs θ x).1.valid ∧ (p.ownClock xs θ x).1.width≤w ∧
    (p.ownClock xs θ x).2≤ownFee xs.length w k := by
  have A:=H.rawClock_fee xs θ V (p.colour x).1 x
  exact ⟨A.1,A.2.1,Nat.add_le_add_right (Nat.add_le_add (H.colour x) A.2.2) 3⟩

#print axioms screenedWall_fee
#print axioms PatchPorts.Limits.ownClock_fee
end KiwiLean.R412.BitWork
