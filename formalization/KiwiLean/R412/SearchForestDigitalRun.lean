import KiwiLean.R412.SearchForestPhysicalPrice
import KiwiLean.R412.SearchForestPriceTimeline
/-! Full materialized forest loop with bit-list prices and rounded demand copies. -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open BitWork Stretch.Cone Stretch.Cone.Run Stretch
variable {X J:Type} [Fintype X] [DecidableEq X]

def fromDemandList (e:EdgeQ X) (c:ℕ) (xs:List X) (src dst:J→X) (o:X) (js:List J) :=
  let n:=Fintype.card X; let k:=depthQ n
  let a:=planQ src dst e c xs js k.1 k.1 univ o n (rankQ e c xs o)
  (a.1,k.2+a.2+n+7)
theorem fromDemandList_val (e:EdgeQ X) (c:ℕ) (xs:List X) (src dst:J→X) (o:X) (ps:List (J×ℕ)) :
    (fromDemandList e c xs src dst o (demandsQ ps).1).1=(pickerQ e c xs src dst o ps).1 := rfl
theorem fromDemandList_work (e:EdgeQ X) (c:ℕ) (xs:List X) (src dst:J→X) (o:X) (ps:List (J×ℕ)) :
    (fromDemandList e c xs src dst o (demandsQ ps).1).2≤(pickerQ e c xs src dst o ps).2 := by
  dsimp only [fromDemandList,pickerQ]; omega
structure BinaryLog (X J:Type) where
  out:List (Result X)
  prices:List (J×Word)
  visits:ℕ
def binaryRounds (e:EdgeQ X) (c:ℕ) (xs:List X) (src dst:J→X) (o:X) (js:List J) (w:ℕ) : ℕ→BinaryLog X J
  | 0 => ⟨[],js.map (fun j=>(j,[true])),4*js.length+1⟩
  | t+1 =>
    let L:=binaryRounds e c xs src dst o js w t
    let B:=binaryDemandBank w L.prices; let a:=fromDemandList e c xs src dst o B.1
    let u:=newBinaryPrices w a.1 xs src dst L.prices
    ⟨L.out++[a.1],u.1,L.visits+B.2+a.2+u.2+L.out.length+9⟩
theorem binaryRounds_width (e:EdgeQ X) (c:ℕ) (xs:List X) (src dst:J→X) (o:X) (js:List J)
    (w t:ℕ) (hw:1≤w) : ∀p∈(binaryRounds e c xs src dst o js w t).prices,p.2.length≤w := by
  cases t with
  | zero =>
    intro p hp; obtain ⟨_,_,rfl⟩:=List.mem_map.mp hp; exact hw
  | succ t =>
    let L:=binaryRounds e c xs src dst o js w t; let B:=binaryDemandBank w L.prices
    let a:=fromDemandList e c xs src dst o B.1; let n:=smallWord w (Fintype.card X)
    exact priceWords_width w (fun j=>distanceFactor w a.1 xs n.1 (dst j) (src j)) L.prices
def binaryWidth (n:ℕ) := storageWidth n+1
theorem binaryWidth_space (n:ℕ) : 1≤binaryWidth n ∧ 2*n<2^binaryWidth n ∧ 2^storageWidth n<2^binaryWidth n := by
  have H:2*n≤storageWidth n := by unfold storageWidth; omega
  have p:0<2^storageWidth n:=pow_pos (by decide) _
  have s:storageWidth n<2^storageWidth n:=Nat.lt_two_pow_self
  unfold binaryWidth; rw [pow_succ]; omega
theorem binaryRounds_exact (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (hx:xs.Nodup) (o:X)
    {G:SimpleGraph X} (H:Represents (edgeVal e) G) (hg:G.Connected) (hn:2≤Fintype.card X)
    (t:ℕ) (ht:t≤Fintype.card X^2) :
    let E:=names H; let js:=(arcMeter e xs).1; let w:=binaryWidth (Fintype.card X)
    let L:=binaryRounds e c xs E.src E.dst o js w t; let A:=runRounds e c xs E.src E.dst o js t
    L.out=A.out ∧ decodedPrices L.prices=A.prices := by
  let E:=names H; let js:=(arcMeter e xs).1; let n:=Fintype.card X; let w:=binaryWidth n
  have W:=binaryWidth_space n
  induction t with
  | zero => exact ⟨rfl,by simp [binaryRounds,runRounds,decodedPrices,List.map_map,Function.comp_def,value]⟩
  | succ t ih =>
    let L:=binaryRounds e c xs E.src E.dst o js w t; let A:=runRounds e c xs E.src E.dst o js t
    have ht':t≤n^2:=(Nat.le_succ t).trans ht
    obtain ⟨out,read⟩:=ih ht'
    change L.out=A.out at out; change decodedPrices L.prices=A.prices at read
    have bytes:=binaryRounds_width e c xs E.src E.dst o js w t W.1
    let B:=binaryDemandBank w L.prices
    have bank:=true_price_digit_pass e c xs hv hx o H hg hn t ht' L.prices bytes read
    have be:B.1=(demandsQ A.prices).1:=bank.1
    let a:=fromDemandList e c xs E.src E.dst o B.1; let p:=pickerQ e c xs E.src E.dst o A.prices
    have ap:a.1=p.1 := by dsimp only [a]; rw [be]; exact fromDemandList_val ..
    have bw:=exact_bank_width e c xs hv hx o H hg hn t ht'
    have cap (u:Arc (edgeVal e)×Word) (hu:u∈L.prices) :
        value u.2*(n+rank a.1.test (E.dst u.1) (E.src u.1))<2^w := by
      have mem:(u.1,value u.2)∈decodedPrices L.prices:=List.mem_map_of_mem hu
      rw [read] at mem
      exact (reprice_word a.1.test _ _ _ (bw.2 _ mem).2).trans_lt W.2.2
    have upd:=newBinaryPrices_val w a.1 xs hv E.src E.dst L.prices W.2.1 cap
    change decodedPrices (newBinaryPrices w a.1 xs E.src E.dst L.prices).1=(reprice a.1 xs E.src E.dst (decodedPrices L.prices)).1 at upd
    rw [read,ap] at upd
    change L.out++[a.1]=A.out++[p.1] ∧ decodedPrices (newBinaryPrices w a.1 xs E.src E.dst L.prices).1=(reprice p.1 xs E.src E.dst A.prices).1
    exact ⟨by rw [out,ap],by rw [ap]; exact upd⟩
def digitalForest (e:EdgeQ X) (c:ℕ) (xs:List X) (o:X) :=
  let n:=Fintype.card X; let js:=arcMeter e xs
  let u:=binaryRounds e c xs (fun j:Arc (edgeVal e)=>j.val.1) (fun j=>j.val.2) o js.1 (binaryWidth n) (n^2)
  (u.out,js.2+u.visits+5)
theorem digitalForest_eq (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (hx:xs.Nodup) (o:X)
    {G:SimpleGraph X} (H:Represents (edgeVal e) G) (hg:G.Connected) (hn:2≤Fintype.card X) :
    (digitalForest e c xs o).1=forest (edgeVal e) xs o :=
  (binaryRounds_exact e c xs hv hx o H hg hn _ le_rfl).1.trans (graphForest_val e c xs hv hx o)
#print axioms binaryRounds_exact
#print axioms digitalForest_eq
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
