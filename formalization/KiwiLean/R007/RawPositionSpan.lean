import KiwiLean.R007.RawObservableSpan
import KiwiLean.R007.FinitePositionTent
/-! Read any noise from the closed span of the actual finite-window position
triples. The decoder uses only position evaluations within the specified cap,
not the endpoint velocities or a conditional representation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Filter
open scoped ENNReal Topology

def compactCells (a b:ℝ):Set Driving :=
  {u|∃t h:ℝ,0≤h ∧ a≤t-h ∧ t+h≤b ∧ u=cellLoad t h}

theorem read_finite_position_closure {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) {a b T:ℝ} (ha:0≤a) (hb:b≤T) {u:Driving}
    (hu:u∈(Submodule.span ℝ (compactCells a b)).topologicalClosure):
    ∃ B:(Icc a b→ℝ)→ℝ,Measurable B ∧
      ∀ᵐw ∂P,B (fun t:Icc a b=>J (interior T t.val) w)=J u w := by
  apply read_closed_span J (fun w=>fun t:Icc a b=>J (interior T t.val) w) _ hu
  rintro v ⟨t,h,h0,l,r,rfl⟩
  let p:Icc a b:=⟨t,by constructor <;> linarith⟩
  let q:Icc a b:=⟨t+h,by constructor <;> linarith⟩
  let z:Icc a b:=⟨t-h,by constructor <;> linarith⟩
  let c:=exp (h/2)+exp (-h/2)
  exact ⟨fun f=>c*f p-f q-f z,((measurable_const.mul (measurable_pi_apply p)).sub
    (measurable_pi_apply q)).sub (measurable_pi_apply z),
    (finite_noise_cell_readout J h0 (ha.trans l) (r.trans hb)).symm⟩
#print axioms read_finite_position_closure
end KiwiLean.R007.Gaussian
