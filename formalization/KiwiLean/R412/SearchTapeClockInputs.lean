import KiwiLean.R412.SearchTapeClockHistory
import KiwiLean.R412.SearchTapeStoredValid
import KiwiLean.R412.SearchTapeClockPathCost
import KiwiLean.R412.SearchTapeClockScales
import KiwiLean.R412.SearchTapeSheetReads
import KiwiLean.R412.SearchTapeSignalFields

/-! Plug graph-row data and the flat, already parsed board into the
clock. The random input uses the index in the original reversed fold,
not the height of the current tower. Every cell path is Bellman on the
chosen signed binary LP vector and the actual stored parent colours. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 230000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact PrivateGrid Adaptive
variable {X I E:Type} {N m M R l T t w:ℕ}

structure ClockCart (X I:Type) (m:ℕ) where
  xs:List X
  names:List I
  root:X
  eq:X→X→Bool×ℕ
  mass:I→QRead
  support:I→X→Bool×ℕ
  bound:QRead
  base:QRead
  scale:ℕ→QRead
  baseAt:ℕ→X→X→Fin m×ℕ
  extraAt:ℕ→ℕ→X→X→X→Fin m×ℕ
  profile:TapeRow m→ℕ→X→X→QRead
  blocked:TapeRow m→ℕ→X→Bool×ℕ

def ClockCart.tag (p:ClockCart X I m) (M:ℕ):Cell X M→Cell X M→Bool×ℕ:=bothKeys ordinalTest p.eq
def ClockCart.ink (p:ClockCart X I m) (M h:ℕ) : PanelSlot→QRead
  | .dup=>textNat M
  | .b=>p.bound
  | .K=>p.base
  | .scale=>p.scale h
  | _=>(zeroTape,2)
def ClockCart.flow (p:ClockCart X I m) (M h:ℕ) (i:Form.ClockField) :=
  (Form.clockFlow i).run (p.ink M h)

def ClockCart.namedPath (p:ClockCart X I m) (hm:0<M) (v:TapeRow m) (s:TapeTower X M)
    (h:ℕ) (a:Cell X M) := let tag:=p.tag M
  let c:=centerAt (seedAt s p.eq tag) (selectAt s hm p.eq tag) h a s.root
  pathMeter p.eq (makeLinks p.baseAt p.extraAt c h) (p.baseAt h) v p.xs

def ClockCart.slide (p:ClockCart X I m) (hm:0<M) (sh:SupplySheet X E R M N l T t) (v:TapeRow m)
    (j:Fin R) (s:TapeStage X M) (h:ℕ) (i:Fin (N+1)):LiveStep X I M T where
  xs:=p.xs
  names:=p.names
  eq:=p.eq
  tag:=p.tag M
  item:=optionalTest (p.tag M)
  mass:=p.mass
  support:=p.support
  blocked:=p.blocked v h
  path:=p.namedPath hm v s.tree h
  profile:=p.profile v h
  width:=p.flow M h .width
  small:=p.flow M h .small
  theta:=p.flow M h .theta
  cap:=p.flow M h .cap
  scale:=p.scale h
  bySlot:=fun | none=>p.flow M h .width | some _=>p.flow M h .inner
  colours:=fun a z u x=>sh.clockWord p.eq (j,i,some a,z,u,x)
  fresh:=fun z u x=>sh.clockWord p.eq (j,i,none,z,u,x)

def ClockCart.play (p:ClockCart X I m) (hm:0<M) (sh:SupplySheet X E R M N l T t)
    (v:TapeRow m) (j:Fin R):=clockHistory hm p.root (p.slide hm sh v j) (N+1) id

variable [Fintype X] [DecidableEq X]
structure ClockCart.Reads (p:ClockCart X I m) (v:TapeRow m) (Q:Kit X I M N m):Prop where
  vals:v.point=Q.values
  xs:p.xs=Q.vertices
  cover:∀x,x∈p.xs
  once:p.xs.Nodup
  eq:∀x y,(p.eq x y).1=true ↔ x=y
  names:∀i,i∈p.names ↔ i∈Q.labels.labels
  nameOnce:p.names.Nodup
  mass:∀i∈p.names,GoodRead (p.mass i) (Q.labels.mass i)
  support:∀i∈p.names,∀x,(p.support i x).1=true ↔ x∈Q.labels.points i
  bound:GoodRead p.bound Q.b
  base:GoodRead p.base Q.K
  scales:∀h≤N,GoodRead (p.scale h) (Q.s h)
  baseAt:∀h≤N,∀x y,(p.baseAt h x y).1=Q.coor.base h x y
  extraAt:∀h≤N,∀k<h,∀u x y,(p.extraAt h k u x y).1=Q.coor.extra h k u x y
  profile:∀h≤N,∀x y,GoodRead (p.profile v h x y) (Q.profile h x y)
  blocked:∀h≤N,∀x,(p.blocked v h x).1=true ↔ x∈Q.blocked h
theorem ClockCart.Reads.card {p:ClockCart X I m} {v:TapeRow m} {Q:Kit X I M N m} (H:p.Reads v Q):
    Q.vertices.length=Fintype.card X:=by
  rw [←H.xs,←List.toFinset_card_of_nodup H.once,show p.xs.toFinset=Finset.univ by ext; simp [H.cover],
    Finset.card_univ]

omit [Fintype X] [DecidableEq X] in
theorem ClockCart.Reads.flow {p:ClockCart X I m} {v:TapeRow m} {Q:Kit X I M N m} (H:p.Reads v Q) (h:ℕ)
    (hn:h≤N) (i:Form.ClockField):GoodRead (p.flow M h i) (Form.clockValue Q h i) := by
  let f:=p.ink M h;let value:=fun j=>(f j).1.read
  have good (j:PanelSlot):(f j).1.valid:=by
    cases j <;>first|exact zeroTape_ok.2.1|exact H.bound.1|exact H.base.1|exact (H.scales h hn).1
  let W:=((textNat M).1.width+p.bound.1.width+p.base.1.width+(p.scale h).1.width+1)
  let K:=((textNat M).2+p.bound.2+p.base.2+(p.scale h).2+2)
  have F (j:PanelSlot):(f j).1.valid ∧ (f j).1.read=value j ∧ (f j).1.width≤W ∧ (f j).2≤K :=by
    refine ⟨good j,rfl,?_⟩
    cases j <;> dsimp only [f,ClockCart.ink,W,K] <;> (try rw [zeroTape_ok.2.2]) <;>constructor <;>omega
  have U:=Form.clockFlow_wire Q h f value (textNat_read M).2.1 H.bound.2 H.base.2 (H.scales h hn).2 W K F i
  exact ⟨U.1,U.2.1⟩

theorem ClockCart.Reads.fields {p:ClockCart X I m} {v:TapeRow m} {Q:Kit X I M N m} (H:p.Reads v Q)
    (hm:0<M) (sh:SupplySheet X E R M N l T t) (ok:v.ok) (j:Fin R) (i:Fin (N+1))
    (s:TapeStage X M) (can:s.Canonical) (h:ℕ) (hn:h≤N) (u:Kit.Deal X M T)
    (U:∀a z e x,value (sh.clockWord p.eq (j,i,some a,z,e,x)).1=(u.1 a z e x).val)
    (V:∀z e x,value (sh.clockWord p.eq (j,i,none,z,e,x)).1=(u.2 z e x).val) :
    (p.slide hm sh v j s h i).Fields Q hm s h u :=by
  let tag:=p.tag M;let L:=p.slide hm sh v j s h i
  have E:∀a b,(tag a b).1=true ↔ a=b:=bothKeys_eq _ _ ordinalTest_true H.eq
  refine ⟨H.xs,H.cover,H.once,H.eq,E,optionalTest_spec tag E,H.names,H.nameOnce,H.mass,H.support,H.blocked h hn,?_,
    fun x y=>(can.read p.eq x y).1,H.profile h hn,H.flow h hn .width,H.flow h hn .small,H.flow h hn .theta,
    H.flow h hn .cap,(H.scales h hn).2,?_,U,V⟩
  · intro a x y
    let c:=centerAt (seedAt s.tree p.eq tag) (selectAt s.tree hm p.eq tag) h a s.tree.root
    have B:=pathMeter_read p.eq H.eq (makeLinks p.baseAt p.extraAt c h) (p.baseAt h) v ok Q.vertices H.card x y
    have Z:=clockPath_value_at s.tree hm p.eq tag H.eq Q v ok H.vals p.baseAt p.extraAt h (H.baseAt h hn)
      (H.extraAt h hn) H.card a x y
    change (pathMeter _ _ _ _ p.xs _ _).1.valid ∧ (pathMeter _ _ _ _ p.xs _ _).1.read=_
    rw [H.xs];exact ⟨B.1.1,Z⟩
  intro u;cases u with | none=>exact H.flow h hn .width | some a=>exact H.flow h hn .inner

theorem ClockCart.play_read (p:ClockCart X I m) (v:TapeRow m) (Q:Kit X I M N m) (H:p.Reads v Q)
    (hm:0<M) (ok:v.ok) (sh:SupplySheet X E R M N l T t) (j:Fin R) (d:Fin (N+1)→Kit.Deal X M T)
    (U:∀i a z e x,value (sh.clockWord p.eq (j,i,some a,z,e,x)).1=((d i).1 a z e x).val)
    (V:∀i z e x,value (sh.clockWord p.eq (j,i,none,z,e,x)).1=((d i).2 z e x).val) :
    mapGuard (fun s:TapeStage X M=>s.mean hm p.eq (p.tag M)) (p.play hm sh v j).1=
      Q.checked p.root hm d :=by
  apply clockHistory_view Q hm p.root p.eq (p.tag M) (p.slide hm sh v j) d (N+1) id
  intro h hn u s live i
  exact ⟨rfl,rfl,H.fields hm sh ok j i s (clockHistory_canonical hm p.root (p.slide hm sh v j) h u s live) h (Nat.le_of_lt_succ hn) _ (U i) (V i)⟩

#print axioms ClockCart.Reads.fields
#print axioms ClockCart.play_read
end KiwiLean.R412.BitWork
