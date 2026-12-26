import KiwiLean.R404.Dec26JointWhiteSimulator
import KiwiLean.R404.Dec26GenuineRawTemplates
/-! Full finite read vector using only honest unmodified white paths.
A dark output below is the actual OCCURRENCE of a dark path, not its
complement: the deterministic readout undoes the signed convention.
No convergence or independence of the open observations is assumed. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

def WhitePattern.actual (U:WhitePattern)(b:Bool)(n:ℕ):Set Config:=
 {ω|SingleMove.linkRead (Frame.scaleRect U.board n) (Frame.scaleRect U.source n) (Frame.scaleRect U.target n) b ω}
def WhitePattern.signed (U:WhitePattern)(b:Bool)(n:ℕ):Set Config:=
 if b then U.event n else {ω|rawNegative U.board U.source U.target n ω}

theorem WhitePattern.measurable_event (U:WhitePattern)(n:ℕ):MeasurableSet (U.event n):=by
  let V:=Frame.scaleRect U.board n;let a:=Frame.scaleRect U.source n;let b:=Frame.scaleRect U.target n
  let W:Config→Set Site:=fun ω=>V.sites∩{z|ω z=true}
  change MeasurableSet {ω|across (W ω) a.sites b.sites}
  have eq:{ω|across (W ω) a.sites b.sites}=⋃i:a.sites×b.sites,{ω|Walk (W ω) i.1.val i.2.val}:=by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,hx,y,hy,w⟩=>⟨(⟨x,hx⟩,⟨y,hy⟩),w⟩,fun ⟨i,w⟩=>⟨_,i.1.2,_,i.2.2,w⟩⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro i
  apply measurableSet_walk
  intro z
  by_cases hit:z∈V.sites
  · have same:{ω|z∈W ω}=(fun ω:Config=>ω z) ⁻¹' ({true}:Set Bool):=by
      ext w;simp only [W,mem_ofPred_eq,mem_inter_iff,hit,true_and,mem_preimage,mem_singleton_iff]
    exact same ▸ (measurableSet_singleton true).preimage (measurable_pi_apply z)
  simp [W,hit]

theorem actual_mixed_recovery {I:Type}[Fintype I](U:I→WhitePattern)(color:I→Bool)
    (μ:Measure Config)[IsFiniteMeasure μ]
    (one:∀c:ℕ→Site,Tendsto (fun n=>μ.real (cornerLoss (c n) 20 (n-1))) atTop (𝓝 0))
    (near:∀i,color i=false→WhiteApprox (U i).board (U i).source (U i).target μ){ε:ℝ}(ep:0<ε):
    Nonempty (WhitePanelSimulator μ (fun i=>(U i).actual (color i)) ε):=by
  classical
  let F:=fun i=>(U i).signed (color i)
  have templates (i:I)(δ:ℝ)(dp:0<δ):Nonempty (WhiteApproximant μ (F i) δ):=by
    cases c:color i
    · have eq:F i=(fun n=>{ω|rawNegative (U i).board (U i).source (U i).target n ω}):=by
        funext n
        simp only [F,c,WhitePattern.signed,Bool.false_eq_true,ite_false]
      rw [eq]
      exact negative_template _ _ _ (U i).proper.1 (U i).proper.2 μ one (near i c) dp
    have eq:F i=(U i).event:=by
      funext n
      simp only [F,c,WhitePattern.signed,ite_true]
    rw [eq]
    exact ⟨positive_template (U i) μ dp.le (U i).measurable_event⟩
  obtain ⟨S⟩:=finite_simulator_vector μ F ep templates
  let decode:=fun i T=> if color i then S.accept i T else ¬S.accept i T
  refine ⟨{
    k:=S.k
    denominator:=S.denominator
    Slot:=S.Slot
    finite:=S.finite
    pattern:=S.pattern
    accept:=decode
    mismatch:=?_}⟩
  filter_upwards [S.mismatch] with n ok
  apply (measureReal_mono (μ:=μ) _).trans ok
  rintro ω ⟨i,no⟩
  refine ⟨i,?_⟩
  intro same
  apply no
  cases c:color i
  · have e:¬SingleMove.linkRead (Frame.scaleRect (U i).board (S.k*n)) (Frame.scaleRect (U i).source (S.k*n))
       (Frame.scaleRect (U i).target (S.k*n)) false ω ↔ S.accept i (fun j=>ω∈(S.pattern j).event n):=by
      simpa only [F,c,WhitePattern.signed,Bool.false_eq_true,ite_false,mem_ofPred_eq,rawNegative] using same
    simpa only [WhitePattern.actual,c,decode,Bool.false_eq_true,ite_false,mem_ofPred_eq,not_not] using not_congr e
  simpa only [F,c,WhitePattern.signed,WhitePattern.actual,WhitePattern.event,whiteEvent,decode,ite_true,mem_ofPred_eq] using same

#print axioms actual_mixed_recovery
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
