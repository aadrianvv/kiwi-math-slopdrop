import KiwiLean.R404.Dec26CriticalOrdinarySimulator
import KiwiLean.R404.Dec26DirectMixedLawFromWhite
import KiwiLean.R404.Dec26PhysicalMeshIncrements
/-! All-integer, original-field mixed segment prices from ALL-WHITE
positive intersections only. The physical small-increment condition,
the simulator premise and all geometric charges are discharged; the
ordinary balanced four-arm estimate is isolated for native supply.
No weak process, arbitrary-colour price or conditioned state is assumed. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory ArmMenger Filter GPSPlane.Cutoff.Moment.Seam KiwiLean.R398.Arm
open scoped Classical Topology
noncomputable section

def ActualSegmentLaws (μ:Measure Config):Prop:=∀{I:Type}[Fintype I](U:I→WhitePattern)(b:I→Bool)(rule:(I→Prop)→Prop),
  ∃p:ℝ,Tendsto (fun n=>μ.real {ω|rule (fun i=>ω∈(U i).actual (b i) n)}) atTop (𝓝 p)

theorem original_signed_laws_from_white {K:ℝ}(kp:0≤K)(shell:∀c:Site,∀u v:ℕ,1≤u→u≤v→
      (siteLaw critical).real {ω|shellArms 2 ω c u v}≤K*((u:ℝ)/v)^(5/4:ℝ))
    (white:WhitePatternPrices (siteLaw critical)):ActualSegmentLaws (siteLaw critical):=by
  obtain ⟨C,ξ,cp,xp,four,one⟩:=physical_prices_from_balanced_upper shell
  intro I _ U colour rule
  let F:=fun i=>(U i).actual (colour i)
  apply original_panel_law_from_white F white (fun _ ep=>ordinary_all_white_coupling U colour kp shell ep) rule
  intro j δ dp
  apply one_field_joint_step F j _ rule dp
  intro i ε ep
  let T:=U i
  have valid (P:Rect)(hl:fullLine P):validRect P:=by unfold fullLine at hl;unfold validRect;omega
  have vp:=valid _ T.lengths.1
  have vq:=valid _ T.lengths.2
  have micro (w e:ℕ)(δ:ℝ)(p:0<δ):=fixed_physical_edit_price w e p
  have parent:=original_parent_from_port_price vp vq T.inside.1 T.inside.2 T.disjoint
    (fun w _ pos=>uniform_physical_edit_price w pos)
  have st:=actual_mesh_step T.proper.1 T.proper.2 vp vq T.inside.1 T.inside.2 T.disjoint
    (fun _ hp=>actual_aligned_board_edit T.proper.1 T.proper.2 vp vq T.inside.1 T.inside.2 T.disjoint
       kp cp xp four one parent micro hp) micro j ep
  exact st.mono (fun n h=>h (colour i))

#print axioms original_signed_laws_from_white
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
