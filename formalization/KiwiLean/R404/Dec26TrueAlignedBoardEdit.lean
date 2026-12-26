import KiwiLean.R404.Dec26TrueScaledEditPrice
import KiwiLean.R404.Dec26OriginalWhiteApproximation
/-! For every accuracy one physical refinement suffices for ALL
bounded board edits. The edit size can be chosen afterwards. Uniform
in the actual new board (even n-dependent); no convergence in law is
assumed for any macroscopic crossing in this estimate. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open scoped Classical Topology
noncomputable section

def fixedPortsEdit (D P Q B:Rect)(n:ℕ):Set Config:=
 {ω|¬(SingleMove.linkRead (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n) false ω↔
  SingleMove.linkRead B (Frame.scaleRect P n) (Frame.scaleRect Q n) false ω)}

theorem actual_aligned_board_edit {D P Q:Rect}(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(off:Disjoint P.sites Q.sites)
    {K C ξ:ℝ}(kp:0≤K)(cp:0≤C)(xp:0<ξ)
    (four:∀c:Site,∀n t:ℕ,2≤n → 2≤t → (siteLaw critical).real (gateLoss c n (n*t^8-1))≤K*regularRatio n t^(5/4:ℝ))
    (one:∀c:Site,∀n t:ℕ,2≤n → 2≤t → (siteLaw critical).real (cornerLoss c (n+(n*t^8-1+2)) (n*t^9))≤C*cornerRatio n t^ξ)
    (aperture:∀ε:ℝ,0<ε → ∀ᶠ s:ℕ in atTop,∀t:ℕ,2≤t → ∀ᶠ n:ℕ in atTop,(siteLaw critical).real (baseLoss D P Q s t n)<ε)
    (micro:∀w e:ℕ,∀δ:ℝ,0<δ → ∀ᶠ n:ℕ in atTop,boundedPortFee (siteLaw critical) (n*w) n e δ)
    {ε:ℝ}(ep:0<ε):
    ∃A:ℕ,0<A ∧ ∀e:ℕ,∀ᶠ n:ℕ in atTop,∀B:Rect,(Frame.scaleRect D (A*n)).inside B →
      B.inside ((Frame.scaleRect D (A*n)).grow e) → (siteLaw critical).real (fixedPortsEdit D P Q B (A*n))<ε:=by
  obtain ⟨B,_,bound⟩:=some_coord_bound D
  have third:0<ε/3:=by linarith
  obtain ⟨S,good⟩:=eventually_atTop.mp (aperture _ third)
  let s:=max S 2
  let f:=27*s
  have co:50≤f:=by dsimp only [f,s];omega
  obtain ⟨T,fee⟩:=eventually_atTop.mp (true_budget_ev kp cp xp D P Q B f third)
  let t:=max T 2
  have tp:2≤t:=le_max_right ..
  let A:=baseMag f t
  have mag:0<A:=by
    have fp:0<f:=by omega
    have pp:0<t:=by omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) fp) (pow_pos pp _)
  let _ : Nonempty (familyIndex D P Q B f t):=family_inhabited bound dx dy vp vq pin qin off co tp
  let N:=Fintype.card (RealAtom D P Q B f t)
  let δ:ℝ:=(ε/3)/((N:ℝ)+1)
  have dn:0<(N:ℝ)+1:=by positivity
  have dp:0<δ:=div_pos third dn
  have cash:(N:ℝ)*δ<ε/3:=by
    have free:((N:ℝ)+1)*δ=ε/3:=by dsimp only [δ];field_simp
    linarith only [free,dp]
  refine ⟨A,mag,?_⟩
  intro e
  filter_upwards [good s (le_max_left ..) t tp,micro (4*(2*t^9)) e δ dp,
    eventually_ge_atTop (max 2 (2*e+1))] with n nh pay big
  intro D' wide thin
  have np:2≤n:=by omega
  have fine:2*e<n:=by omega
  have L:=real_family_layout bound dx dy vp vq pin qin off co tp np
  let c:=realCenter D P Q B f t
  let D0:=Frame.scaleRect D A
  let P0:=Frame.scaleRect P A
  let Q0:=Frame.scaleRect Q A
  have dd:2*(n*t^9)=n*(2*t^9):=by ring
  have nt:0<n*t^8:=Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have middle:midWidth (16*(n*t^9)) (n*1) (n*t^8-1)=n*(16*t^9+1+t^8):=by
    rw [midWidth,show n*t^8-1+1=n*t^8 by omega];ring
  have spare:2≤t^8:=by nlinarith only [Nat.pow_le_pow_left tp 8]
  have wide0:(Frame.scaleRect D0 n).inside D':=by simpa only [D0,same_scaled_window] using wide
  have thin0:D'.inside ((Frame.scaleRect D0 n).grow e):=by simpa only [D0,same_scaled_window] using thin
  have calc':=actual_scaled_edit_price (P:=P0) (Q:=Q0) (c:=c) (d:=2*t^9) (r:=1)
    (x:=magnify n (realTip D P f t)) (y:=magnify n (realTip D Q f t))
    (N:=8*t^9+1) (b:=n*t^9) (R:=27*(n*t^9)) fine wide0 thin0 middle
    (by simpa only [P0,Q0,D0,A,c,dd,Nat.mul_one] using L) (siteLaw critical) dp
    (by have z:=Nat.mul_le_mul_left n spare;simp only [Nat.mul_one];omega)
    (fun z=>by simpa only [Nat.mul_one] using four z n t np tp)
    (fun z=>by simpa only [Nat.mul_one] using one z n t np tp)
    (by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using pay)
  have small:=fee t (le_max_left ..) n np
  simp only [P0,Q0,D0,same_scaled_window] at calc'
  change (siteLaw critical).real (baseLoss D P Q s t n)<ε/3 at nh
  have pbase:(siteLaw critical).real (SingleMove.charge (Frame.scaleRect D (A*n)) (Frame.scaleRect P (A*n))
      (Frame.scaleRect Q (A*n)) (27*(n*t^9)))<ε/3:=nh
  unfold fixedPortsEdit
  exact lt_of_le_of_lt calc' (by linarith only [pbase,small,cash])

#print axioms actual_aligned_board_edit
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
