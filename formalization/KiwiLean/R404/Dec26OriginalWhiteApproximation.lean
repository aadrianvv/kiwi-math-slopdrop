import KiwiLean.R404.Dec26TrueUniformFamily
import KiwiLean.R404.Dec26FixedFamilyVote
import KiwiLean.R404.Dec26ActualSharpPositiveProgramme
/-! Full sign-removal estimate on accuracy-dependent integer multiples.
The only probability inputs are scalar upper bounds on the genuine
critical seam/vertex losses and the original rectangular aperture loss.
Every observation in the approximating programme uses the original
open colour, with one and the same underlying percolation sample. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open scoped Classical Topology
noncomputable section

def baseLoss (D P Q:Rect)(s t n:ℕ):Set Config:=
  let b:=baseMag (27*s) t*n
  SingleMove.charge (Frame.scaleRect D b) (Frame.scaleRect P b) (Frame.scaleRect Q b) (27*(n*t^9))
def rawNegative (D P Q:Rect)(b:ℕ)(ω:Config):Prop:=
  ¬SingleMove.linkRead (Frame.scaleRect D b) (Frame.scaleRect P b) (Frame.scaleRect Q b) false ω

theorem original_white_approximation {D P Q:Rect}(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(off:Disjoint P.sites Q.sites)
    {K C ξ:ℝ}(kp:0≤K)(cp:0≤C)(xp:0<ξ)
    (four:∀c:Site,∀n t:ℕ,2≤n→2≤t→(siteLaw critical).real (gateLoss c n (n*t^8-1))≤K*regularRatio n t^(5/4:ℝ))
    (one:∀c:Site,∀n t:ℕ,2≤n→2≤t→(siteLaw critical).real (cornerLoss c (n+(n*t^8-1+2)) (n*t^9))≤C*cornerRatio n t^ξ)
    (aperture:∀ε:ℝ,0<ε→∀ᶠs:ℕ in atTop,∀t:ℕ,2≤t→∀ᶠn:ℕ in atTop,(siteLaw critical).real (baseLoss D P Q s t n)<ε)
    {ε:ℝ}(ep:0<ε):
    ∃ B f t:ℕ,50≤f ∧ 2≤t ∧ 0<baseMag f t ∧
       ∀ᶠ n:ℕ in atTop,(siteLaw critical).real
          {ω|¬(rawNegative D P Q (baseMag f t*n) ω ↔ fixedFamilyVote D P Q B f t n ω)}<ε:=by
  obtain ⟨B,_,bound⟩:=some_coord_bound D
  have half:0<ε/2:=by linarith
  obtain ⟨S,good⟩:=eventually_atTop.mp (aperture _ half)
  let s:=max S 2
  let f:=27*s
  have co:50≤f:=by dsimp only [f,s];omega
  obtain ⟨T,fee⟩:=eventually_atTop.mp (true_budget_ev kp cp xp D P Q B f half)
  let t:=max T 2
  have tp:2≤t:=le_max_right .. 
  have mag:0<baseMag f t:=by
    have fp:0<f:=by omega
    have tp':0<t:=by omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) fp) (pow_pos tp' _)
  refine ⟨B,f,t,co,tp,mag,?_⟩
  let _ : Nonempty (familyIndex D P Q B f t):=family_inhabited bound dx dy vp vq pin qin off co tp
  filter_upwards [good s (le_max_left ..) t tp,eventually_ge_atTop (2:ℕ)] with n loss np
  let L:=real_family_layout bound dx dy vp vq pin qin off co tp np
  have original:=actual_sharp_compiled_price L (siteLaw critical)
    (A:=K*regularRatio n t^(5/4:ℝ)) (B:=C*cornerRatio n t^ξ)
    (fun _=>four _ n t np tp) (fun _=>one _ n t np tp)
  have joined (ω:Config):=actual_family_vote D P Q B f tp (show 0<n by omega) ω
  simp only [joined] at original
  have small:=fee t (le_max_left ..) n np
  change (siteLaw critical).real (SingleMove.charge (Frame.scaleRect D (baseMag f t*n)) (Frame.scaleRect P (baseMag f t*n)) (Frame.scaleRect Q (baseMag f t*n)) (27*(n*t^9)))<ε/2 at loss
  simp only [same_scaled_window] at original
  change (siteLaw critical).real {ω|¬(rawNegative D P Q (baseMag f t*n) ω ↔ fixedFamilyVote D P Q B f t n ω)}≤_ at original
  exact lt_of_le_of_lt original (by linarith only [loss,small])

#print axioms original_white_approximation
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
