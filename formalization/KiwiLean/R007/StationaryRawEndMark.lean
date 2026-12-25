import KiwiLean.R007.UniversalCapReadout
import KiwiLean.R007.CountedCapMarks
/-! Raw endpoint tests as countably many true stationary positions, uniformly in every
translation of the endpoint. The coordinate set and its Borel test are chosen once per
raw mark, and do not depend on the separation of the two ends. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

def rawCapRead {Ω κ:Type} [MeasurableSpace Ω] {P:Measure Ω} (J:Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    (c:ℝ) (u:κ→Driving) (w:Ω) (i:κ):ℝ:=J (whiteShift c (u i)) w

theorem stationary_raw_end_mark {Ω κ:Type} [MeasurableSpace Ω] [Countable κ] {P:Measure Ω}
    (J:Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {R:ℝ} (u:κ→Driving)
    (hu:∀ j,u j∈(Submodule.span ℝ (compactCells 0 R)).topologicalClosure)
    {A:Set (κ→ℝ)} (ma:MeasurableSet A):
    ∃ V:Set (Icc 0 R),∃ E:Set (V→ℝ),V.Countable ∧ MeasurableSet E ∧
      ∀c:ℝ,∀ᵐ w ∂P, rawCapRead J c u w∈A ↔
       (fun t:V=>J (load (c+(t.val:ℝ))) w)∈E:=by
  let I:∀_:ℝ,Driving →ₗᵢ[ℝ] Lp ℝ 2 P:=fun _=>J
  let o:=fun _:ℝ=>(none:Option ℝ)
  have inside : ∀ i T : ℝ, o i = some T → 0 ≤ i + 0 ∧ i + R ≤ T:=by intro i T e;cases e
  choose d m H using fun j=>universal_cap_readout (Ω:=fun _:ℝ=>Ω) (P:=fun _:ℝ=>P)
    I id o inside (hu j)
  let B:=fun x:(Icc 0 R→ℝ)=>fun j:κ=>d j x
  have b:Measurable B:=Measurable.of_eval m
  obtain ⟨V,E,vc,me,eq⟩:=counted_cap_mark (b ma)
  refine ⟨V,E,vc,me,?_⟩
  intro c
  filter_upwards [ae_all_iff.mpr (fun j=>H j c)] with w he
  let obs:=fun t:Icc 0 R=>J (load (c+t.val)) w
  have vals:B obs=rawCapRead J c u w:=funext fun j=>he j
  change rawCapRead J c u w∈A ↔ V.domRestrict obs∈E
  rw [←vals]
  change obs∈B ⁻¹' A ↔ _
  rw [eq]
  rfl
#print axioms stationary_raw_end_mark
end KiwiLean.R007.Gaussian
