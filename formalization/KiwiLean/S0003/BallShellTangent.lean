import KiwiLean.S0003.BallTestIntegral
/-! Genuine sharp integrated convex tangent inequality at the unit sphere. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set

theorem integrated_shell_tangent {X:Type*} [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν]
    (β:ℕ) (R f:X→ℝ) {δ err:ℝ} (pos:∀x,0≤R x) (lower:∀x,1+δ*f x-err≤R x)
    (ri:Integrable (fun x=>(R x)^β) ν) (fi:Integrable f ν):
    ν.real univ+(β:ℝ)*δ*(∫x,f x ∂ν)-(β:ℝ)*err*ν.real univ ≤ ∫x,(R x)^β ∂ν :=by
  let c:=(β:ℝ)*δ
  let b:=1-(β:ℝ)*err
  have p (x:X):b+c*f x ≤ (R x)^β:=by
    have z:=one_add_mul_sub_le_pow (show -1≤R x by linarith only [pos x]) β
    have h:=mul_le_mul_of_nonneg_left (lower x) (Nat.cast_nonneg (α:=ℝ) β)
    dsimp only [b,c];nlinarith only [z,h]
  have q:=integral_mono ((integrable_const b).add (fi.const_mul c)) ri p
  change (∫x,b+c*f x ∂ν)≤_ at q
  rw [integral_add (integrable_const b) (fi.const_mul c),integral_const,integral_const_mul] at q
  change ν.real univ*b+c*(∫x,f x ∂ν) ≤ _ at q
  exact le_trans (le_of_eq (by dsimp only [b,c];ring)) q

#print axioms integrated_shell_tangent
end KiwiLean.S0003
