import KiwiLean.R412.SearchTerminalFinishCost

/-! Bound the number of literal emitted arcs by the input lane bound,
so the final numerical verifier has no output-sensitive oracle. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing Routing.Frame.Stored Stretch.Cone.Run Perturbation.Exact PrivateGrid
variable {n z t e f y v : ℕ}

theorem examineBill_mono_arcs (n f y v N B P K L A A' : ℕ) (h : A≤A') :
    examineBill n f y v N B P K L A≤examineBill n f y v N B P K L A' := by
  have H : tableStep n A N n≤tableStep n A' N n:=by unfold tableStep;dsimp only;gcongr
  have R : rateTargetBill n N A≤rateTargetBill n N A':=by unfold rateTargetBill;gcongr
  have M := max_le_max (le_refl (rateSourceBill v)) R
  have K' : rateStepBill n v (max v (n*N)) (max (rateSourceBill v) (rateTargetBill n N A))≤
      rateStepBill n v (max v (n*N)) (max (rateSourceBill v) (rateTargetBill n N A')):=by
    unfold rateStepBill ratioTapeBill intTapeBill
    gcongr
  unfold examineBill
  gcongr

theorem terminalFinish_uniform (i : (Fin n⊕Fin z)≃Fin t)
    (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (closed : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (d : Fin n→Fin n→ℕ×ℕ) (N limit : ℕ)
    (D : Diagram (Fin y) (Fin f)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin v)) (m : Fin v→Fin n⊕Fin z)
    (P K B L : ℕ) (hp : ∀ i,(order i).1.length≤P) (hk : ∀ i,(order i).2≤K)
    (hv : ∀ x y,(d x y).1≤B) (hl : ∀ x y,(d x y).2≤L) :
    (terminalFinish i xs piece src dst closed order d N limit D u g m).2≤
      examineBill t f y v limit (max N B) (P+2) (ordinalPathBill n z t f P K xs.length)
        (ordinalFeeBill n z t f L xs.length) (2*(f*(P+2)))+3 := by
  let p:=ordinalPaths i (framePathPaid xs piece src dst closed order)
  let c:=ordinalFees i (frameFeePaid xs piece d N)
  have H (g : Fin f):=ordinalPaths_work i xs piece src dst closed order g P K hp hk
  have C (g : Fin f) (x y : Fin t):=ordinalFees_work i xs piece d N B L g x y hv hl
  have A:=(terminalArcs_cost p c (P+2) (ordinalPathBill n z t f P K xs.length)
    (ordinalFeeBill n z t f L xs.length) (fun g=>(H g).1) (fun g=>(H g).2)
    (fun g x y=>(C g x y).2)).1
  have E:=terminalFinish_work i xs piece src dst closed order d N limit D u g m P K B L hp hk hv hl
  exact E.trans (Nat.add_le_add_right (examineBill_mono_arcs _ _ _ _ _ _ _ _ _ _ _ A) 3)

#print axioms terminalFinish_uniform
end KiwiLean.R412.BitWork
