import KiwiLean.R033.ProjectedBlockSum
import KiwiLean.R033.OrdinaryPrefixRead
import KiwiLean.R033.ThreePieceRead
import KiwiLean.R033.MiddleBlock
/-! Full finite-degree (not an asymptotic or truncated-polynomial target)
comparison for the signed polynomial with its *own* physical Kac
reference path. The other end can be read from its original, jointly
coupled stream and is priced by a terminal wall, including the 1 or 3
middle coefficients. Swapping the two streams gives the other ordering. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem physical_polynomial_envelope (F:FBM (1/2)) {n:ℕ}(hn:Even n)
    (L U:DyadicWorld F)(M:ℕ→ℝ)
    (goodL:∀i,fullPrimitiveMatch F (2^i) (L i))(goodU:∀i,fullPrimitiveMatch F (2^i) (U i))
    (sg:Bool)(t:ℝ):
    let H:=2*(n/4)
    let R:ℝ:=(H:ℝ)+2
    let N:=prefixCover H
    let s:ℝ:=if sg then -1 else 1
    |shiftedKacRead (n+1) (threePiece n H (ordinaryPhysicalStream F L) (ordinaryPhysicalStream F U) M) s t-
       ∑i∈range N,refPiece F L i R sg t|≤
      (∑i∈range N,ownCharge F L i R t)+sqrt 2*middleMark n R M*blockProfile (log R) t+
      (∑i∈range N,oppositeCharge F U i R t):=by
  let H:=2*(n/4)
  let N:=prefixCover H
  let R:ℝ:=(H:ℝ)+2
  let J:ℝ:=(n:ℝ)+4
  let s:ℝ:=if sg then -1 else 1
  let l:=fun i=>physicalAtomRead F (2^i) (L i) sg false (actualStart i) R J t
  let u:=fun i=>physicalAtomRead F (2^i) (U i) sg true (actualStart i) R J t
  let m:=∑j∈middleSlots n,pulse t ((j:ℝ)+2)*(s^j*M j)
  let w:=fun i=>refPiece F L i R sg t
  have Hcap:2*H≤n:=by dsimp only [H];omega
  have rev:2*R≤J:=by dsimp only [R,J];exact_mod_cast (show 2*(H+2)≤n+4 by omega)
  have ss:s^2=1:=by cases sg <;>norm_num [s]
  have source:shiftedKacRead (n+1) (threePiece n H (ordinaryPhysicalStream F L) (ordinaryPhysicalStream F U) M) s t=
      (∑i∈range N,l i)+m+(∑i∈range N,u i):=by
    rw [three_piece_Kac hn Hcap _ _ _ ss t]
    have front:=original_prefix_as_physical F L N H (prefixCover_large H) J t sg false
    have back:=original_prefix_as_physical F U N H (prefixCover_large H) J t sg true
    exact congrArg₂ (·+·) (congrArg (·+m) front) back
  have lb:|(∑i∈range N,l i)-(∑i∈range N,w i)|≤∑i∈range N,ownCharge F L i R t:=
    (projected_block_sums F L goodL sg rev t).1
  have ub:|∑i∈range N,u i|≤∑i∈range N,oppositeCharge F U i R t:=
    (projected_block_sums F U goodU sg rev t).2
  have mb:|m|≤sqrt 2*middleMark n R M*blockProfile (log R) t:=by
    simpa only [m,s,H,R,Nat.cast_mul,Nat.cast_ofNat,Bool.false_eq_true,ite_false] using middle_read n M sg false t
  change |shiftedKacRead (n+1) (threePiece n H (ordinaryPhysicalStream F L) (ordinaryPhysicalStream F U) M) s t-(∑i∈range N,w i)|≤_
  rw [source,show ((∑i∈range N,l i)+m+(∑i∈range N,u i))-(∑i∈range N,w i) =
         ((∑i∈range N,l i)-(∑i∈range N,w i))+m+(∑i∈range N,u i) by ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add lb mb)) ub)
#print axioms physical_polynomial_envelope
end KiwiLean.R033
