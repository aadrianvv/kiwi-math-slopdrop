import KiwiLean.R412.SearchForestDigitalRun
/-! Genuine total cost of all n² binary price rounds. Bounds pay for
the measured recursive cone constructor, tree BFS, full integer banks,
small-word encoding, complete append and vertex-pair input scans. -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open BitWork Stretch.Cone Stretch.Cone.Run Stretch
variable {X J:Type} [Fintype X] [DecidableEq X]

def updateCost (n s l w:ℕ) :=
  (1+n*(220*(w+2)^2+2))+(1+l*(factorCost n s w+220*(w+2)^2+4))+3
theorem binary_update_cost (w:ℕ) (hw:1≤w) (a:Result X) (xs:List X) (hv:∀u,u∈xs) (hl:xs.length=Fintype.card X)
    (src dst:J→X) (ps:List (J×Word)) (h:∀p∈ps,p.2.length≤w) :
    (newBinaryPrices w a xs src dst ps).2≤updateCost (Fintype.card X) a.steps ps.length w := by
  let n:=Fintype.card X; let nw:=smallWord w n; let f:=fun j=>distanceFactor w a xs nw.1 (dst j) (src j)
  have both (j:J) : (f j).2≤factorCost n a.steps w ∧ (f j).1.length≤w := by
    refine ⟨distanceFactor_work w hw a xs hv hl _ (smallWord_len ..) _ _,?_⟩
    exact evalBinary_width w .plus nw.1 (smallWord w (treeDistance a xs (dst j) (src j)).1).1
  have P:=priceWords_work w _ f ps both h; have N:=smallWord_work w n hw
  exact Nat.add_le_add_right (Nat.add_le_add N P) 3

def digitalStepCost (n c:ℕ) :=
  bankBitCost (binaryWidth n) (n^2)+forestCost n c+updateCost n (treeCap n) (n^2) (binaryWidth n)+n^2+9
def digitalCost (n c:ℕ) := arcEntryCost n c+(4*n^2+1+n^2*digitalStepCost n c)+5
theorem bankCost_mono (w l m:ℕ) (h:l≤m) : bankBitCost w l≤bankBitCost w m := by
  unfold bankBitCost entryWork; gcongr
theorem updateCost_mono (n s a l m w:ℕ) (hs:s≤a) (hl:l≤m) : updateCost n s l w≤updateCost n a m w := by
  unfold updateCost factorCost distanceCharge; gcongr
theorem binaryRounds_work (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c) (xs:List X) (hv:∀u,u∈xs)
    (hl:xs.length=Fintype.card X) (hx:xs.Nodup) (o:X) {G:SimpleGraph X} (H:Represents (edgeVal e) G) (hg:G.Connected)
    (hn:2≤Fintype.card X) (t:ℕ) (ht:t≤Fintype.card X^2) :
    let E:=names H; let js:=(arcMeter e xs).1; let n:=Fintype.card X
    (binaryRounds e c xs E.src E.dst o js (binaryWidth n) t).visits≤4*n^2+1+t*digitalStepCost n c := by
  let E:=names H; let js:=(arcMeter e xs).1; let n:=Fintype.card X; let w:=binaryWidth n
  let _ :=active H hg hn
  have hp:=arcs_order e xs hv hx; have hj:=arc_card (edgeVal e)
  have hjs:js.length≤n^2 := by
    have hh:=hp.length_eq; simp only [length_toList,card_univ] at hh; exact hh.le.trans hj
  have hw:=binaryWidth_space n
  induction t with
  | zero => change 4*js.length+1≤4*n^2+1+0*digitalStepCost n c; omega
  | succ t ih =>
    have ht':t≤n^2:=(Nat.le_succ t).trans ht
    let L:=binaryRounds e c xs E.src E.dst o js w t; let A:=runRounds e c xs E.src E.dst o js t
    let D:=binaryDemandBank w L.prices; let a:=fromDemandList e c xs E.src E.dst o D.1
    let p:=pickerQ e c xs E.src E.dst o A.prices; let u:=newBinaryPrices w a.1 xs E.src E.dst L.prices
    obtain ⟨out,read⟩:=binaryRounds_exact e c xs hv hx o H hg hn t ht'
    change L.out=A.out at out; change decodedPrices L.prices=A.prices at read
    have bytes:=binaryRounds_width e c xs E.src E.dst o js w t hw.1
    obtain ⟨b,bc⟩:=true_price_digit_pass e c xs hv hx o H hg hn t ht' L.prices bytes read
    change D.1=(demandsQ A.prices).1 at b; change D.2≤bankBitCost w L.prices.length at bc
    have ap:a.1=p.1 := by dsimp only [a]; rw [b]; exact fromDemandList_val ..
    have ac:a.2≤p.2 := by dsimp only [a]; rw [b]; exact fromDemandList_work ..
    have orig:=runRounds_val e c xs hv E.src E.dst o js hp t; have spec:=rounds_spec (edgeVal e) xs o E t
    let z:=demand (edgeVal e) xs o E t
    have origprices:A.prices=bank js z := by rw [orig.2,spec.1,read_store]
    have olen:L.prices.length≤n^2 := by
      have eq:=congrArg List.length (read.trans origprices)
      simp only [decodedPrices,bank,List.length_map] at eq; exact eq.le.trans hjs
    have tree:a.1.steps≤treeCap n := by
      rw [ap]; dsimp only [p]; rw [origprices,pickerQ_val e c xs hv E.src E.dst o js hp z]
      exact (oracle_tree o E H hv hg hn hj (show ∀j,0<z j from weight_pos _ (by omega) _)).2.2.1
    have len:L.out.length=t := by
      rw [out,orig.1,spec.2,List.length_map,List.length_range]
    have UIh:=binary_update_cost w hw.1 a.1 xs hv hl E.src E.dst L.prices bytes
    have U:u.2≤updateCost n (treeCap n) (n^2) w := UIh.trans (updateCost_mono n _ _ _ _ w tree olen)
    have B:D.2≤bankBitCost w (n^2):=bc.trans (bankCost_mono w _ _ olen)
    have pc:p.2≤(runRounds e c xs E.src E.dst o js (t+1)).visits := by
      change p.2≤A.visits+p.2+(reprice p.1 xs E.src E.dst A.prices).2+A.out.length+9; omega
    have pref:=runRounds_work e c he xs hv hl o E H hg hn js hp hj (t+1) ht
    have N:a.2≤forestCost n c := by
      have prev: a.2≤4*n^2+1+(t+1)*roundCost n c := (ac.trans pc).trans pref
      have maxCost:(t+1)*roundCost n c≤n^2*roundCost n c := Nat.mul_le_mul_right _ (show t+1≤n^2 from ht)
      have jump:=prev.trans (Nat.add_le_add_left maxCost (4*n^2+1)); unfold forestCost; omega
    have pay:D.2+a.2+u.2+L.out.length+9≤digitalStepCost n c :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add B N) U) (len.le.trans ht')) 9
    have past:=ih ht'; change L.visits≤4*n^2+1+t*digitalStepCost n c at past
    change L.visits+D.2+a.2+u.2+L.out.length+9≤4*n^2+1+(t+1)*digitalStepCost n c
    rw [Nat.succ_mul t]; omega

theorem digitalForest_work (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c) (xs:List X) (hv:∀u,u∈xs)
    (hl:xs.length=Fintype.card X) (hx:xs.Nodup) (o:X) {G:SimpleGraph X} (H:Represents (edgeVal e) G) (hg:G.Connected)
    (hn:2≤Fintype.card X) : (digitalForest e c xs o).2≤digitalCost (Fintype.card X) c :=
  Nat.add_le_add_right (Nat.add_le_add (arcs_work e c he xs hl) (binaryRounds_work e c he xs hv hl hx o H hg hn _ le_rfl)) 5
#print axioms binary_update_cost
#print axioms binaryRounds_work
#print axioms digitalForest_work
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
