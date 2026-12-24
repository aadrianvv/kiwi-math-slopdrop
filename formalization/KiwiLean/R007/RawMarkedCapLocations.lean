import KiwiLean.R007.RawMarkedCapProxy
import KiwiLean.R007.MarkedPinnedWhiteCap
/-! Convert two raw end events to two translated counted sets of positions for the
actual white soft-cap proxy. Only the location of each recording changes with S. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal

def leftRawTimes {R L:ℝ} (h:R≤L) (V:Set (Icc 0 R)) (i:V):Iic (0:ℝ):=
    ⟨(i.val:ℝ)-L,sub_nonpos.mpr (i.val.property.2.trans h)⟩
def rightRawTimes {R:ℝ} (L:ℝ) (V:Set (Icc 0 R)) (i:V):ℝ:=L-R+(i.val:ℝ)
theorem left_raw_time_bound {R L:ℝ} (h:R≤L) (V:Set (Icc 0 R)) (i:V):
    -L≤(leftRawTimes h V i:ℝ):=by dsimp [leftRawTimes];linarith [i.val.property.1]
theorem right_raw_time_bound {R L:ℝ} (h:R≤L) (V:Set (Icc 0 R)) (i:V):
    rightRawTimes L V i∈Icc 0 L:=by
  dsimp [rightRawTimes];constructor <;> linarith [i.val.property.1,i.val.property.2]

theorem raw_pinned_locations {Ω α β:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Gaussian.Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {R L:ℝ} (h:R≤L)
    (S D η e:ℝ) (u:α→Gaussian.Driving) (v:β→Gaussian.Driving)
    (A:Set (α→ℝ)) (B:Set (β→ℝ)) {V W:Set (Icc 0 R)} {G:Set (V→ℝ)} {H:Set (W→ℝ)}
    (left:∀ᵐw ∂P,rawCapRead J 0 u w∈A ↔ (fun t:V=>J (load (0+(t.val:ℝ))) w)∈G)
    (right:∀ᵐw ∂P,rawCapRead J (L+S+L-R) v w∈B ↔
      (fun t:W=>J (load ((L+S+L-R)+(t.val:ℝ))) w)∈H):
    P.real (rawPinCap J R L S D η e u v A B)=
    P.real (markedWhiteCap J L S D η e (leftRawTimes h V) (rightRawTimes L W) G H):=by
  have a:∀t:V,L+(leftRawTimes h V t:ℝ)=0+(t.val:ℝ):=fun t=>by dsimp [leftRawTimes];ring
  have b:∀t:W,L+(S+rightRawTimes L W t)=(L+S+L-R)+(t.val:ℝ):=fun t=>by dsimp [rightRawTimes];ring
  apply congrArg ENNReal.toReal;apply measure_congr
  filter_upwards [left,right] with w x y
  apply propext
  simp only [rawPinCap,rawEndpointMark,whiteCapProxy,markedWhiteCap,mem_inter_iff,mem_preimage,mem_ofPred_eq,a,b]
  tauto
#print axioms raw_pinned_locations
end KiwiLean.R007.Gaussian
