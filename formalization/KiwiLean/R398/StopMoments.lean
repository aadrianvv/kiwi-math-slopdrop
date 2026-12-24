import KiwiLean.R398.StopFar

/-!
# Unnormalized angular moments of an actual history cell

Both moment hypotheses are real. No estimate depending on the complex
frequency occurs in them. A zero-mass cell contributes zero identically.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Complex Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

def Block.Testable (B : Block) : Prop :=
  MeasurableSet B.cell ∧
  (∀ f : State → ℂ, IntegrableOn (fun ω => f (B.next ω)) B.cell (siteLaw critical)) ∧
  (∀ f : State → ℝ, IntegrableOn (fun ω => f (B.next ω)) B.cell (siteLaw critical))

theorem Trace.testable {U : Set Site} (T : Trace U) (fin : U.Finite) (i : T.Index) :
    (T.block i).Testable :=
  ⟨T.cell_measurable fin i,fun f => (T.integrable fin f (i.1.val+1)).integrableOn,
    fun f => (T.integrable fin f (i.1.val+1)).integrableOn⟩

def Block.mean (B : Block) (g : State → ℝ) :=
  ∫ ω in B.cell, g (B.next ω) ∂siteLaw critical

def Block.total (B : Block) (f : Config → ℝ) :=
  ∫ ω in B.cell, f ω ∂siteLaw critical

structure Moments (B : Block) (ε K D : ℝ) : Prop where
  gap : ε ≤ 2*π-B.start.angle
  jump : ∀ ω ∈ B.cell, Jump (mesh ε) K B.start (B.next ω)
  first : 2*K*mesh ε ≤ B.start.angle →
    |B.mean (centered B.start)| * distEnd B.start.angle ^ 2 ≤ D * mesh ε ^ 3 * B.mass
  second : 2*K*mesh ε ≤ B.start.angle →
    |B.mean (variance B.start)| * distEnd B.start.angle ≤ D * mesh ε ^ 3 * B.mass

theorem Block.Testable.integrate {B : Block} (h : B.Testable) (s : ℂ) :
    B.delta (signal s) =
      (∫ ω in B.cell, residual s B.start (B.next ω) ∂siteLaw critical) +
      (linearCoef s B.start * (B.mean (centered B.start):ℂ) +
        quadraticCoef s B.start * (B.mean (variance B.start):ℂ)) := by
  let f := fun ω => signal s (B.next ω) - signal s B.start
  let a := fun ω => linearCoef s B.start * (centered B.start (B.next ω):ℂ)
  let b := fun ω => quadraticCoef s B.start * (variance B.start (B.next ω):ℂ)
  have fi : IntegrableOn f B.cell (siteLaw critical) :=
    h.2.1 (fun w => signal s w - signal s B.start)
  have ai : IntegrableOn a B.cell (siteLaw critical) :=
    h.2.1 (fun w => linearCoef s B.start * (centered B.start w:ℂ))
  have bi : IntegrableOn b B.cell (siteLaw critical) :=
    h.2.1 (fun w => quadraticCoef s B.start * (variance B.start w:ℂ))
  have eq : (∫ ω in B.cell, residual s B.start (B.next ω) ∂siteLaw critical) =
      B.delta (signal s) - ((∫ ω in B.cell, a ω ∂siteLaw critical) +
        (∫ ω in B.cell, b ω ∂siteLaw critical)) := by
    rw [← integral_add ai bi]
    exact integral_sub fi (ai.add bi)
  rw [eq]
  have ofR (g : State → ℝ) :
      (∫ ω in B.cell, (g (B.next ω) : ℂ) ∂siteLaw critical) = (B.mean g:ℂ) :=
    integral_ofReal (𝕜 := ℂ) (μ := (siteLaw critical).restrict B.cell) (f := fun ω => g (B.next ω))
  unfold a b
  rw [integral_const_mul,integral_const_mul,ofR (centered B.start),
    ofR (variance B.start),sub_add_cancel]

theorem far_price {B : Block} (active : B.Active) {ε : ℝ} (ep : 0 < ε)
    (far : mesh ε ≤ B.start.angle) :
    B.price ε = weight ε B.start.angle * mesh ε ^ 3 * B.mass := by
  have xp := (mesh_pos ep).trans_le far
  rw [Block.price,Block.occupation,Block.work,ite_eq_left active,max_eq_left far,weight,mesh]
  field_simp

theorem near_price {B : Block} (active : B.Active) {ε K : ℝ} (ep : 0 < ε) (kp : 1 ≤ K)
    (near : B.start.angle ≤ 2*K*mesh ε) :
    mesh ε ^ 2 * B.mass ≤ 2*K*B.price ε := by
  have up := mesh_pos ep
  have mp := B.mass_nonneg
  have rp := zero_lt_one.trans_le kp
  have xp : 0 < max B.start.angle (mesh ε) := lt_max_of_lt_right up
  have bound : max B.start.angle (mesh ε) ≤ 2*K*mesh ε :=
    max_le near (by nlinarith)
  rw [Block.price,Block.occupation,Block.work,ite_eq_left active,mul_add]
  apply le_add_of_le_of_nonneg _ (by positivity)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right bound mp]

end
end KiwiLean.R398.Arm.Transform.Stop
