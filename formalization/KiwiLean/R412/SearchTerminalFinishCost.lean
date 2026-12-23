import KiwiLean.R412.SearchTerminalFinish
import KiwiLean.R412.SearchTerminalExamineCost

/-! Bounded original output-label rendering and numeric checking on
every finite attempt. The explicit frame size bound is inherited
from the actual populated lane order, not a correctness assumption. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing Stretch.Cone.Run Perturbation.Exact PrivateGrid
variable {n z t e f y v : ℕ}

def ordinalPathBill (n z t f P K q : ℕ) :=
  1+q*(f+2)+K+(P+1)*(n+z+1)+4+(P+3)*(n+z+t+1)
def ordinalFeeBill (n z t f K q : ℕ) :=
  1+q*(f+2)+K+3+2*(n+z+t+1)

theorem ordinalPaths_work (i : (Fin n⊕Fin z)≃Fin t)
    (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (closed : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (g : Fin f) (P K : ℕ)
    (hp : ∀ i,(order i).1.length≤P) (hk : ∀ i,(order i).2≤K) :
    (ordinalPaths i (framePathPaid xs piece src dst closed order) g).1.length≤P+2 ∧
    (ordinalPaths i (framePathPaid xs piece src dst closed order) g).2≤ordinalPathBill n z t f P K xs.length := by
  let p:=framePathPaid xs piece src dst closed order g
  have H:=framePathPaid_work xs piece src dst closed order g P K hp hk
  refine ⟨by change (p.1.map i).length≤_;rw [List.length_map];exact H.1,?_⟩
  have L : p.1.length≤P+2:=H.1
  have C : (p.1.length+1)*(n+z+t+1)≤(P+3)*(n+z+t+1):=Nat.mul_le_mul_right _ (by omega)
  have B : p.2≤1+xs.length*(f+2)+K+(P+1)*(n+z+1)+4:=H.2
  change p.2+(p.1.length+1)*(n+z+t+1)≤_
  unfold ordinalPathBill
  omega

theorem ordinalFees_work (i : (Fin n⊕Fin z)≃Fin t)
    (xs : List (Fin e)) (piece : Fin e→Fin f) (d : Fin n→Fin n→ℕ×ℕ)
    (N B K : ℕ) (g : Fin f) (x y : Fin t)
    (hv : ∀ x y,(d x y).1≤B) (hk : ∀ x y,(d x y).2≤K) :
    (ordinalFees i (frameFeePaid xs piece d N) g x y).1≤max N B ∧
    (ordinalFees i (frameFeePaid xs piece d N) g x y).2≤ordinalFeeBill n z t f K xs.length := by
  let a:=i.symm x
  let b:=i.symm y
  have H:=frameFeePaid_work xs piece d N K g a b hk
  constructor
  · change (frameFeePaid xs piece d N g a b).1≤max N B
    unfold frameFeePaid
    dsimp only
    split
    · exact le_max_left ..
    · cases a <;> cases b <;> first | exact (hv _ _).trans (le_max_right ..) | exact le_max_left ..
  · change (frameFeePaid xs piece d N g a b).2+2*(n+z+t+1)≤_
    unfold ordinalFeeBill
    omega

theorem terminalFinish_work (i : (Fin n⊕Fin z)≃Fin t)
    (xs : List (Fin e)) (piece : Fin e→Fin f) (src dst : Fin f→Fin n⊕Fin z)
    (closed : Fin e→Bool) (order : Fin e→List (Fin n)×ℕ) (d : Fin n→Fin n→ℕ×ℕ) (N limit : ℕ)
    (D : Diagram (Fin y) (Fin f)) (u : Fin y→Fin n⊕Fin z) (g : Adj (Fin v)) (m : Fin v→Fin n⊕Fin z)
    (P K B L : ℕ) (hp : ∀ i,(order i).1.length≤P) (hk : ∀ i,(order i).2≤K)
    (hv : ∀ x y,(d x y).1≤B) (hl : ∀ x y,(d x y).2≤L) :
    let paths:=ordinalPaths i (framePathPaid xs piece src dst closed order)
    let fees:=ordinalFees i (frameFeePaid xs piece d N)
    (terminalFinish i xs piece src dst closed order d N limit D u g m).2≤
      examineBill t f y v limit (max N B) (P+2) (ordinalPathBill n z t f P K xs.length)
        (ordinalFeeBill n z t f L xs.length) (terminalArcs paths fees).1.length+3 := by
  let p:=ordinalPaths i (framePathPaid xs piece src dst closed order)
  let c:=ordinalFees i (frameFeePaid xs piece d N)
  have H (g : Fin f):=ordinalPaths_work i xs piece src dst closed order g P K hp hk
  have C (g : Fin f) (x y : Fin t):=ordinalFees_work i xs piece d N B L g x y hv hl
  have E:=terminalExamine_work p c D (i∘u) g (i∘m) limit (max N B) (P+2)
    (ordinalPathBill n z t f P K xs.length) (ordinalFeeBill n z t f L xs.length)
    (fun g=>(H g).1) (fun g=>(H g).2) (fun g x y=>(C g x y).1) (fun g x y=>(C g x y).2)
  exact Nat.add_le_add_right E 3

#print axioms terminalFinish_work
end KiwiLean.R412.BitWork
