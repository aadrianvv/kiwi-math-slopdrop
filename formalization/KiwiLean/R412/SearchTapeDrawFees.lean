import KiwiLean.R412.SearchTapeReachedFees
import KiwiLean.R412.SearchTapePaintShape
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
theorem popField_le (w:ℕ)(v:Word):(popField w v).1.1.length≤w:=by
  induction w generalizing v with
  | zero=>rfl
  | succ w ih=>cases v with
    | nil=>exact Nat.zero_le _
    | cons b r=>exact Nat.succ_le_succ (ih r)
theorem fetchField_le {Y:Type} (eq:Y→Y→Bool×ℕ) (w:ℕ) (keys:List (Y×Word)) (i:Y):
    (fetchField eq w keys i).1.length≤w:=popField_le w _
end KiwiLean.R412.BitWork
/-! Raw readers for the literal paint and shift from the optimizer's
shared input word. The signed grid address is not free, and no
abstract uniform row/mass data are supplied by the caller. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p s a.o List.mem_finRange)
local notation "P" => (a.expectedPage H s p)
local notation "M" => (4096*(C).j)
local notation "A" => (cutBound (C).N (Fintype.card (C).X))
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "S" => a.sweepSource

local notation "raw" => a.charge.1
local notation "sh" b => codeSheet C (P).img.points (books).es.data (List.ofFn b)
theorem pageAddressFees:
    (∀x y,((cart).eq x y).2≤a.addressCash) ∧ (∀e f,((dev).edge e f).2≤a.addressCash) ∧
    (∀x y,((cart).eq x y).2≤a.colourKeyFee) ∧ (∀x y,((cart).tag M x y).2≤a.colourKeyFee):=by
  have E (x y:(C).X):((cart).eq x y).2≤a.addressCash:=((P).img.pointWire_spec (P).keys x y).2.trans (Nat.le_add_right ..)
  have size:(books).es.data.length≤shelfAxes h:=by
    have d:=listing_size (books).es.data (books).es.total (books).es.unique
    have maxE:=Finset.le_sup (f:=fun a:Shape h=>a.standardWords.edges.length) (Finset.mem_univ a.z.2.key)
    rw [d];simpa only [Shape.standardWords,Finset.length_toList,Finset.card_univ] using maxE
  have sameM:= (a.priceRegisters p s).2.2.2.2.1
  refine ⟨E,?_,?_,?_⟩
  · intro e f;apply ((books).es.sameKey_spec (P).img.width e f).2.trans
    unfold addressCash;apply le_trans _ (Nat.le_add_left ..);gcongr
  · intro x y;exact (E x y).trans (by dsimp only [colourKeyFee];omega)
  intro x y;rw [show a.colourKeyFee=2*M+2+a.addressCash+3 by dsimp only [colourKeyFee];rw [sameM]]
  exact bothKeys_fee _ _ ordinalTest_work E x y
theorem actual_draw_fees (b:CoinField (C).words):
    (∀j v i x,((sh b).paintWord (cart).eq (j,v,i,x)).1.length≤M+5 ∧
      ((sh b).paintWord (cart).eq (j,v,i,x)).2≤a.levelReadFee) ∧
    ∀z,((sh b).slotWord (cart).eq (dev).edge (C).w z).1.length≤(C).w ∧
      ((sh b).slotWord (cart).eq (dev).edge (C).w z).2≤a.sharedReadFee:=by
  obtain ⟨_,paint,window,_,mass,_,_,_,count,_⟩:=a.priceRegisters p s
  obtain ⟨_,np,ns⟩:=a.priceWordLengths p s b
  obtain ⟨X,E,_,_⟩:=a.pageAddressFees p s
  have Q:=sheetWords_fee (sh b) (cart).eq (dev).edge a.addressCash a.addressCash (C).w X E
  constructor
  · intro j v i x
    exact ⟨fetchField_le ..,by simpa only [levelReadFee,np,paint,mass,count] using Q.2.1 (j,v,i,x)⟩
  intro z
  exact ⟨fetchField_le ..,by simpa only [sharedReadFee,ns,paint,mass,window] using Q.2.2 z⟩
theorem reachedPaint (b:CoinField (C).words)
    (q:ActiveRecord (TapeStage (C).X M) (C).m) (live:((cart).attempt (C).positive (C).bits A raw (sh b)).1=some (some q))
    (st:TapeStage (C).X M) (kept:q.2=some st):
    let r:=((dev).reportSheet M (C).l q.1 st).1
    let pp:=checkedPaint (C).positive (cart).xs (cart).root (cart).eq ((cart).tag M) (fun j v i x=>(sh b).paintWord (cart).eq (j,v,i,x)) (r.distance (dev).eq)
    pp.2≤a.savedPaintFee ∧ ∀rs,pp.1=some (some rs)→rs.length=(C).l+4 ∧
      ∀i∈rs,i.2.names.length≤M*a.m ∧ i.2.pads.length≤a.m:=by
  intro r pp
  let coins:=fun j v i x=>(sh b).paintWord (cart).eq (j,v,i,x)
  have D:=((a.reachedFees p s b q live st kept).2.1)
  have W:1≤a.savedDist.width:=Nat.le_add_left ..
  obtain ⟨E,T⟩:=(a.pageAddressFees p s).2.2
  have Y:=checkedPaint_fee (C).positive (cart).xs (cart).root (cart).eq ((cart).tag M) coins (r.distance (dev).eq)
    a.savedDist.width a.levelReadFee a.savedDist.fee a.colourKeyFee W (a.actual_draw_fees p s b).1
    (fun x y=>(D x y).2) E T
  have xs:=(a.priceSizes p s).1
  obtain ⟨_,paint,_,_,mass,_,_,_,count,_⟩:=a.priceRegisters p s
  refine ⟨by simpa only [savedPaintFee,xs,paint,mass,count] using Y,?_⟩
  intro rs hz
  simpa only [xs] using checkedPaint_shape (C).positive (cart).xs (cart).root (cart).eq ((cart).tag M) coins (r.distance (dev).eq) rs hz
#print axioms actual_draw_fees
#print axioms reachedPaint
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
