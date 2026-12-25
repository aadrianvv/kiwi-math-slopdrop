import KiwiLean.R007.ExactMovingMeshCover
import KiwiLean.R007.DurfeeWindowShape
import Mathlib.Analysis.Complex.ExponentialBounds
/-! An actual split at L=floor(M/4) and two consecutive reserve
blocks of length floor(M/16) always fit every typical Durfee side.
All numerical constants here are independent of side, area or parity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory Filter Real Set
open scoped ENNReal Topology
def quarterSide (M:ℝ):ℕ:=⌊M/4⌋₊
def reserveSixteenth (M:ℝ):ℕ:=⌊M/16⌋₊
def lateRemainder (M:ℝ)(d:ℕ):ℕ:=d-(quarterSide M+2*reserveSixteenth M)
theorem quarter_split_geometry {M:ℝ}(big:32≤M)(d:ℕ)(lo:M/2≤(d:ℝ))(hi:(d:ℝ)≤M):
    let L:=quarterSide M;let N:=reserveSixteenth M
    0<L ∧ 1≤N ∧ M/4≤(L:ℝ)+1 ∧ M/8≤(L:ℝ) ∧ M/32≤(N:ℝ) ∧
    ((L+2*N:ℕ):ℝ)≤M ∧ L+(2*N+lateRemainder M d)=d ∧ ((2*N+lateRemainder M d:ℕ):ℝ)≤M:=by
  intro L N
  have mp:0<M:=by linarith
  have l0:(L:ℝ)≤M/4:=Nat.floor_le (by positivity)
  have l1:M/4<(L:ℝ)+1:=Nat.lt_floor_add_one _
  have n0:(N:ℝ)≤M/16:=Nat.floor_le (by positivity)
  have n1:M/16<(N:ℝ)+1:=Nat.lt_floor_add_one _
  have pp:(1:ℝ)≤L:=by linarith
  have pn:(1:ℝ)≤N:=by linarith
  have cover:(L:ℝ)+2*N≤d:=by linarith
  have ch:L+2*N≤d:=by exact_mod_cast cover
  have Mbound:((L+2*N:ℕ):ℝ)≤M:=by push_cast;linarith
  have e:L+(2*N+lateRemainder M d)=d:=by change L+(2*N+(d-(L+2*N)))=d;omega
  have Z:2*N+lateRemainder M d≤d:=by omega
  exact ⟨by exact_mod_cast (lt_of_lt_of_le zero_lt_one pp),by exact_mod_cast pn,l1.le,by linarith,by linarith,
    Mbound,e,(show ((2*N+lateRemainder M d:ℕ):ℝ)≤d by exact_mod_cast Z).trans hi⟩
theorem central_side_half_to_one {M:ℝ}(mp:0<M)(d:ℕ){r:ℝ}(small:r≤1/8)
    (H:|(d:ℝ)-M*SideCLT.b|<r*M):M/2≤(d:ℝ) ∧ (d:ℝ)≤M:=by
  have E:=abs_lt.mp H
  have T:=mul_le_mul_of_nonneg_right small mp.le
  have b1:5/8<SideCLT.b:=by unfold SideCLT.b;linarith only[Real.log_two_gt_d9]
  have b2:SideCLT.b<7/8:=by unfold SideCLT.b;linarith only[Real.log_two_lt_d9]
  constructor
  · nlinarith only[E.1,T,mul_lt_mul_of_pos_left b1 mp]
  · nlinarith only[E.2,T,mul_lt_mul_of_pos_left b2 mp]
#print axioms quarter_split_geometry
#print axioms central_side_half_to_one
end KiwiLean.R007.BlockFourier.MacroBridge
