import KiwiLean.R412.SearchTerminalExamineCost
import KiwiLean.R412.SearchTerminalFinish

/-! No supplied bound on the rational price of a successful (possibly
false) candidate. The valid numerator/denominator word is selected from
actual path/source-distance ratios in the host verification. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
namespace KiwiLean.R412.BitWork
open Routing Routing.Frame.Stored Stretch.Cone.Run Routing.Diagram.Search
open scoped Classical
variable {n f y v e z t:ℕ}
theorem award_width (path : Fin f→List (Fin n)×ℕ) (fee : Fin f→Fin n→Fin n→ℕ×ℕ)
    (g : Adj (Fin v)) (m : Fin v→Fin n) (N : ℕ) :
    let B:=max v (n*N)
    (terminalRate (BFSWork.distance g (List.finRange v))
      (priceCell (terminalArcs path fee).1 (List.finRange n) N n) m
      ((List.finRange v) ×ˢ (List.finRange v))).1.2.width≤3*(B+3)+1 := by
  dsimp only
  let src:=BFSWork.distance g (List.finRange v)
  let es:=(terminalArcs path fee).1
  let dst:=priceCell es (List.finRange n) N n
  let B:=max v (n*N)
  let K:=max (rateSourceBill v) (rateTargetBill n N es.length)
  have hs (x y : Fin v) : (src x y).1≤B:=by
    rw [show (src x y).1=rank g x y from BFSWork.distance_value g _ (fun i=>by simp) x y]
    exact (rank_bound g x y).trans (le_max_left ..)
  have hd (x y : Fin n) : (dst x y).1≤B:=(priceCell_bound es N x y).trans (le_max_right ..)
  have cs (x y : Fin v) : (src x y).2≤K:=by
    have H:=BFSWork.distance_work g (List.finRange v) x y
    simp only [Fintype.card_fin,List.length_finRange] at H
    exact H.trans (le_max_left ..)
  have cd (x y : Fin n) : (dst x y).2≤K:=by
    have H:=priceCell_work es (List.finRange n) N n x y
    simp only [List.length_finRange] at H
    exact H.trans (le_max_right ..)
  exact (terminalRate_work src dst m B K hs hd cs cd ((List.finRange v) ×ˢ (List.finRange v))).1


theorem examine_price {path:Fin f→List (Fin n)×ℕ} {fee:Fin f→Fin n→Fin n→ℕ×ℕ}
    (D:Diagram (Fin y) (Fin f)) (u:Fin y→Fin n) (g:Adj (Fin v)) (m:Fin v→Fin n) (N:ℕ)
    (q:Fraction) (good:(terminalExamine path fee D u g m N).1=some q) :
    CertifiedTape q ∧ q.width≤3*(max v (n*N)+3)+1:=by
  let src:=BFSWork.distance g (List.finRange v)
  let dst:=priceCell (terminalArcs path fee).1 (List.finRange n) N n
  let pairs:=(List.finRange v) ×ˢ (List.finRange v)
  let r:=terminalRate src dst m pairs
  have E:r.1.2=q:=by
    unfold terminalExamine at good;dsimp only at good;split at good
    · split at good
      · exact Option.some.inj good
      contradiction
    contradiction
  exact E ▸ ⟨(terminalRate_read src dst m pairs).1,award_width path fee g m N⟩

theorem finish_price (i:(Fin n⊕Fin z)≃Fin t)
    (xs:List (Fin e)) (piece:Fin e→Fin f) (src dst:Fin f→Fin n⊕Fin z)
    (closed:Fin e→Bool) (order:Fin e→List (Fin n)×ℕ) (d:Fin n→Fin n→ℕ×ℕ) (N lim:ℕ)
    (D:Diagram (Fin y) (Fin f)) (u:Fin y→Fin n⊕Fin z) (g:Adj (Fin v)) (m:Fin v→Fin n⊕Fin z)
    (p:Frame (Fin n⊕Fin z) (Fin f)×Fraction)
    (live:(terminalFinish i xs piece src dst closed order d N lim D u g m).1=some p):
    CertifiedTape p.2 ∧ p.2.width≤3*(max v (t*lim)+3)+1:=by
  let ps:=ordinalPaths i (framePathPaid xs piece src dst closed order)
  let cs:=ordinalFees i (frameFeePaid xs piece d N)
  let r:=terminalExamine ps cs D (i∘u) g (i∘m) lim
  change r.1.map _=some p at live
  obtain ⟨q,h,e⟩:=Option.map_eq_some_iff.mp live
  have eq:q=p.2:=congrArg Prod.snd e
  exact eq ▸ examine_price D (i∘u) g (i∘m) lim q h
#print axioms examine_price
#print axioms finish_price
end KiwiLean.R412.BitWork
