import KiwiLean.R404.Dec26SparseAllMeshLaw
import KiwiLean.R404.Dec26TrueMixedRecovery
import KiwiLean.R404.Dec26AnyConditionalSimulator
/-! Reduction directly on the original integer-scale law. Only ordinary
all-white intersection prices are assumed, not prices for arbitrary
occurrence patterns or a red cluster-space state. The signed decoder,
plus true small increments, upgrades its arithmetically sparse
coupling to an ordinary joint limit on EVERY integer. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section

theorem priced_all_white_programme {I:Type}[Fintype I](μ:Measure Config)[IsFiniteMeasure μ]
    (white:WhitePatternPrices μ)(U:I→WhitePattern)(rule:(I→Prop)→Prop):
    ∃p:ℝ,Tendsto (fun n=>μ.real {ω|rule (fun i=>ω∈(U i).event n)}) atTop (𝓝 p):=by
  apply finite_formula_from_eligible (fun _=>μ) (fun n i=>(U i).event n)
      (fun n i=>(U i).measurable_event n) (fun _=>True) _ rule (fun T=>by simp)
  intro A _
  obtain ⟨p,h⟩:=white (fun j:A=>U j.val)
  refine ⟨p,h.congr (fun n=>congrArg μ.real ?_)⟩
  ext ω
  simp [GPSPlane.Cutoff.Moment.Corridor.cylinder]

theorem original_panel_law_from_white {I:Type}(F:I→ℕ→Set Config)
    (white:WhitePatternPrices (siteLaw critical))
    (sim:∀δ:ℝ,0<δ→Nonempty (WhitePanelSimulator (siteLaw critical) F δ))
    (rule:(I→Prop)→Prop)(shift:∀j:ℕ,∀η:ℝ,0<η→∀ᶠ n:ℕ in atTop,
       |(siteLaw critical).real {ω|rule (fun i=>ω∈F i (n+j))}-
        (siteLaw critical).real {ω|rule (fun i=>ω∈F i n)}|<η):
    ∃p:ℝ,Tendsto (fun n=>(siteLaw critical).real {ω|rule (fun i=>ω∈F i n)}) atTop (𝓝 p):=by
  apply KiwiLean.R404.PhysicalMeshRecovery.limit_from_shift_and_multiples _ shift
  intro δ dp
  obtain ⟨S⟩:=sim (δ*1) (mul_pos dp zero_lt_one)
  let _ : Fintype S.Slot:=S.finite
  obtain ⟨p,h⟩:=priced_all_white_programme (siteLaw critical) white S.pattern (fun t=>rule (fun i=>S.accept i t))
  have inf:=tendsto_add_atTop_nat 1
  refine ⟨S.k,S.denominator,_,p,h.comp inf,?_⟩
  filter_upwards [inf.eventually (S.under_any_condition dp.le zero_lt_one)] with n near
  have fee:=near Set.univ (by simp) (fun _=>rule)
  have entire:(siteLaw critical).real (Set.univ:Set Config)=1:=by simp
  simpa only [Set.univ_inter,entire,div_one,WhitePanelSimulator.decoded,Function.comp_apply] using fee

#print axioms priced_all_white_programme
#print axioms original_panel_law_from_white
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
