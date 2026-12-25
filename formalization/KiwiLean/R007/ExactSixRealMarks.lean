import KiwiLean.R007.ExactIncomingTarget
import KiwiLean.R007.ExactTwoEarlyMarkedLaws
import KiwiLean.R007.ExactGridOffsetLimit
/-! Six real observations (two independent low signed tolerances and
their four centered individual wing areas) determine both genuine late
size targets and every row and reverse-column offset. The cancellations
are literal, not mere Gaussian independence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
def centeredWingMark (M:ℝ)(p:0<M){L:ℕ}(x:Fin L→ℕ):ℝ:=
  ((arrayMass x:ℝ)-chargeMean 1 (@rawRates L M p 0))/(M*sqrt M)
def normalizedLowTriple (M:ℝ)(p:0<M){L:ℕ}(lp:0<L)(x:ArrayPair L):ℝ×ℝ×ℝ:=
  (cutTolerance lp (contrastRow x)/sqrt M,centeredWingMark M p x.1,centeredWingMark M p x.2)
theorem true_two_low_area_coords (M:ℝ)(p:0<M){L:ℕ}(x:ArrayPair L):
    earlyAreaMark M p L x=centeredWingMark M p x.1+centeredWingMark M p x.2:=by
  unfold earlyAreaMark centeredWingMark
  ring
theorem true_low_contrast_coords (M:ℝ)(p:0<M){L:ℕ}(x y:Fin L→ℕ):
    (earlyEnd x y:ℝ)/(M*sqrt M)=centeredWingMark M p x-centeredWingMark M p y:=by
  unfold earlyEnd centeredWingMark;push_cast;ring

theorem six_marks_give_all (M:ℕ→ℝ)(P:∀n,0<M n)(L:ℕ→ℕ)(lp:∀n,0<L n)
    (x y:∀n,ArrayPair (L n))(A B:ℝ×ℝ×ℝ)
    (row:Tendsto (fun n=>normalizedLowTriple (M n) (P n) (lp n) ((x n).1,(y n).1)) atTop (𝓝 A))
    (col:Tendsto (fun n=>normalizedLowTriple (M n) (P n) (lp n) ((y n).2,(x n).2)) atTop (𝓝 B)):
    Tendsto (fun n=>earlyAreaMark (M n) (P n) (L n) (x n)) atTop (𝓝 (A.2.1+B.2.2)) ∧
    Tendsto (fun n=>earlyAreaMark (M n) (P n) (L n) (y n)) atTop (𝓝 (A.2.2+B.2.1)) ∧
    Tendsto (fun n=>cutTolerance (lp n) (contrastRow ((x n).1,(y n).1))/sqrt (M n)) atTop (𝓝 A.1) ∧
    Tendsto (fun n=>cutTolerance (lp n) (contrastRow ((y n).2,(x n).2))/sqrt (M n)) atTop (𝓝 B.1) ∧
    Tendsto (fun n=>(earlyEnd (x n).1 (y n).1:ℝ)/(M n*sqrt (M n))) atTop (𝓝 (A.2.1-A.2.2)) ∧
    Tendsto (fun n=>(earlyEnd (y n).2 (x n).2:ℝ)/(M n*sqrt (M n))) atTop (𝓝 (B.2.1-B.2.2)):=by
  change Tendsto (fun n => (cutTolerance (lp n) (contrastRow ((x n).1,(y n).1))/sqrt (M n),centeredWingMark (M n) (P n) (x n).1,centeredWingMark (M n) (P n) (y n).1)) atTop (𝓝 A) at row
  change Tendsto (fun n => (cutTolerance (lp n) (contrastRow ((y n).2,(x n).2))/sqrt (M n),centeredWingMark (M n) (P n) (y n).2,centeredWingMark (M n) (P n) (x n).2)) atTop (𝓝 B) at col
  have xa := (continuous_fst.tendsto A).comp row
  have ya := (continuous_fst.tendsto B).comp col
  have xr := (continuous_fst.tendsto A.2).comp ((continuous_snd.tendsto A).comp row)
  have yr := (continuous_snd.tendsto A.2).comp ((continuous_snd.tendsto A).comp row)
  have xc := (continuous_snd.tendsto B.2).comp ((continuous_snd.tendsto B).comp col)
  have yc := (continuous_fst.tendsto B.2).comp ((continuous_snd.tendsto B).comp col)
  refine ⟨?_,?_,xa,ya,?_,?_⟩
  · simpa only[Function.comp_apply, true_two_low_area_coords] using xr.add xc
  · simpa only[Function.comp_apply, true_two_low_area_coords] using yr.add yc
  · simpa only[Function.comp_apply, true_low_contrast_coords _ (P _)] using xr.sub yr
  · simpa only[Function.comp_apply, true_low_contrast_coords _ (P _)] using yc.sub xc
#print axioms six_marks_give_all
end KiwiLean.R007.BlockFourier.MacroBridge



