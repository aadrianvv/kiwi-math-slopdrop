import KiwiLean.R412.SearchForestBinaryBank
import KiwiLean.R412.SearchForestBitCharge

/-! No external budget for a forest price is needed in the binary copy pass:
the actual multiple-weights state supplies all hypotheses, at every round. -/
set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open BitWork Stretch.Cone Stretch.Cone.Run Stretch
variable {X J:Type}

def decodedPrices (ps:List (J×Word)) := ps.map (fun p=>(p.1,value p.2))
theorem word_total_nat (ps:List (J×Word)) : sumVal Prod.snd ps=gathered (decodedPrices ps) := by
  simp only [sumVal,gathered,decodedPrices,List.map_map,Function.comp_def]
theorem copyRows_flat (m T:ℕ) (ps:List (J×ℕ)) :
    (copyRows m T ps).1=ps.flatMap (fun p=>List.replicate (m*p.2/T+1) p.1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [copyRows,List.flatMap_cons,ih]
def bankBitCost (w l:ℕ) := (1+l*(220*(w+2)^2+3))+(1+l*(220*(w+2)^2+3))+(1+l*entryWork w l)+4
theorem binary_bank_ok (n:ℕ) (ps:List (J×Word)) (len:ps.length≤n^2)
    (sl:∀p∈ps,p.2.length≤storageWidth n+1) (prices:∀p∈ps,value p.2≤2^priceWidth n) :
    let a:=binaryDemandBank (storageWidth n+1) ps
    a.1=(demandsQ (decodedPrices ps)).1 ∧ a.2≤bankBitCost (storageWidth n+1) ps.length := by
  let w:=storageWidth n; let P:=decodedPrices ps
  have lp:P.length=ps.length:=List.length_map ..
  have H (p:J×ℕ) (h:p∈P) : p.2≤2^priceWidth n := by
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp h; exact prices q hq
  have bank:=bank_word_ops n P (lp ▸ len) H
  have inc:2^w<2^(w+1) := by rw [pow_succ]; have h:=pow_pos (by decide : 0<2) w; omega
  have hL:ps.length+1<2^(w+1) := by
    have le:n^2+1≤w:=by unfold w storageWidth; omega
    exact (show ps.length+1≤w by omega).trans_lt ((show w<2^w from Nat.lt_two_pow_self).trans inc)
  have ht:sumVal Prod.snd ps<2^(w+1) := by rw [word_total_nat]; exact bank.1.trans_lt inc
  have hp (p:J×Word) (h:p∈ps) : p.2.length≤w+1 ∧ ps.length*value p.2<2^(w+1) := by
    have mem:(p.1,value p.2)∈P:=List.mem_map_of_mem h
    have cap:=(bank.2 (p.1,value p.2) mem).1
    rw [lp] at cap; exact ⟨sl p h,cap.trans_lt inc⟩
  have q:=binaryDemandBank_exact (w+1) ps (by omega) hL ht hp
  refine ⟨q.1.trans ?_,q.2⟩
  change _=(copyRows P.length (bankTotal P).1 P).1
  rw [copyRows_flat,lp,show (bankTotal P).1=sumVal Prod.snd ps from (word_total_nat ps).symm]
  simp only [P,decodedPrices,List.flatMap_map,entry]

variable [Fintype X] [DecidableEq X]
theorem true_price_digit_pass (e:EdgeQ X) (c:ℕ) (xs:List X) (hv:∀u,u∈xs) (hx:xs.Nodup) (o:X) {G:SimpleGraph X}
    (H:Represents (edgeVal e) G) (hg:G.Connected) (hn:2≤Fintype.card X) (t:ℕ) (ht:t≤Fintype.card X^2)
    (ps:List (Arc (edgeVal e)×Word))
    (bytes:∀p∈ps,p.2.length≤storageWidth (Fintype.card X)+1)
    (read:decodedPrices ps=(runRounds e c xs (names H).src (names H).dst o (arcMeter e xs).1 t).prices) :
    let w:=storageWidth (Fintype.card X)+1
    let P:=(runRounds e c xs (names H).src (names H).dst o (arcMeter e xs).1 t).prices
    (binaryDemandBank w ps).1=(demandsQ P).1 ∧ (binaryDemandBank w ps).2≤bankBitCost w ps.length := by
  have B:=exact_bank_width e c xs hv hx o H hg hn t ht
  have len:ps.length≤Fintype.card X^2:=by
    have l:=congrArg List.length read
    simp only [decodedPrices,List.length_map] at l; exact l.le.trans B.1
  have prices (p:Arc (edgeVal e)×Word) (hp:p∈ps) : value p.2≤2^priceWidth (Fintype.card X) := by
    have mem:(p.1,value p.2)∈decodedPrices ps:=List.mem_map_of_mem hp
    rw [read] at mem; exact (B.2 _ mem).2
  have u:=binary_bank_ok _ ps len bytes prices
  exact ⟨u.1.trans (congrArg (fun L=>(demandsQ L).1) read),u.2⟩
#print axioms binary_bank_ok
#print axioms true_price_digit_pass
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

