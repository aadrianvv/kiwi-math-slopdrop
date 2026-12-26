import KiwiLean.R404.Dec26SparsePositiveSource
import KiwiLean.R404.Dec26OriginalWhiteApproximation
/-! Package the actual positive and negative raw reads for finite sparse
joint limits. Template bits always sample the same configuration. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

def WhiteApprox (D P Q:Rect)(μ:Measure Config):Prop:=∀ε:ℝ,0<ε→
  ∃B f t:ℕ,50≤f ∧ 2≤t ∧ 0<baseMag f t ∧ ∀ᶠ n:ℕ in atTop,
  μ.real {ω|¬(rawNegative D P Q (baseMag f t*n) ω↔fixedFamilyVote D P Q B f t n ω)}<ε

def positive_template (U:WhitePattern)(μ:Measure Config){δ:ℝ}(dp:0≤δ)
    (me:∀n,MeasurableSet (U.event n)):WhiteApproximant μ U.event δ where
  k:=1
  denominator:=by decide
  Slot:=Unit
  finite:=inferInstance
  sample:=fun n _=>U.event n
  measured:=fun n _=>me n
  eligible:=fun _=>True
  source:=fun _ _=>Or.inl ⟨U,fun _=>rfl⟩
  vote:=fun T=>T ()
  erase:=fun _=>by simp
  error:=by
    simp only [one_mul,iff_self,not_true_eq_false,Set.ofPred_false,measureReal_empty]
    exact Eventually.of_forall (fun _=>dp)

theorem negative_template (D P Q:Rect)(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (μ:Measure Config)[IsFiniteMeasure μ]
    (one:∀c:ℕ→Site,Tendsto (fun n=>μ.real (cornerLoss (c n) 20 (n-1))) atTop (𝓝 0))
    (approx:WhiteApprox D P Q μ){δ:ℝ}(dp:0<δ):
    Nonempty (WhiteApproximant μ (fun n=>{ω|rawNegative D P Q n ω}) δ):=by
  obtain ⟨B,f,t,co,tp,mag,err⟩:=approx _ dp
  let c:=realCenter D P Q B f t;let s:=baseMag f t
  let x:=realTip D P f t;let y:=realTip D Q f t
  let ds:=Frame.scaleRect D s;let ps:=Frame.scaleRect P s;let qs:=Frame.scaleRect Q s
  let _ : Fintype (familyIndex D P Q B f t):=halfFinite .. 
  exact ⟨{
    k:=s
    denominator:=mag
    Slot:=RealAtom D P Q B f t
    finite:=inferInstance
    sample:=fixedFamilyEvent D P Q B f t
    measured:=fun n i=>atomEvent_measurable ds c (2*t^9) 1 n i
    eligible:=baseEnabled D P Q B f t
    source:=fun i yes=>classify_true_atom dx dy (by omega:0<f) tp i yes μ one
    vote:=fun T=>readProgram ds ps qs c (2*t^9) 1 (t^8-1) (16*t^9+1+t^8) x y T
    erase:=fun T=>masked_program ds ps qs c _ _ _ _ x y T
    error:=err.mono (fun _ q=>q.le)}⟩

#print axioms positive_template
#print axioms negative_template
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
