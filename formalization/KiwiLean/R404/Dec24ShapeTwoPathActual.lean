import KiwiLean.R404.Dec24ShapeTrueEquicontinuity
import KiwiLean.R404.Dec24ShapeTrueTentLimit
import KiwiLean.R404.Dec24ShapeTwoPathModulus

/-! Any two moving near-critical paths with the same tilt and target
positive mass give the same *scaled* marked single-volume atom, for
arbitrary compact spatial evaluation products. The grids may differ. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology
open RectangleCrossing

theorem two_paths_true_marked_atom {lam v:ℝ} (vp:0<v) (P:Bool→NearCriticalSpatialPath lam)
    {T:ℝ} (tail:SpatialFiniteTailBound P T) (good:∀L:ℝ,∃K≥L,GoodSpatialCutoff P K)
    (sides:∀s:ℕ,0<s→CrosscutTwoSides s) (fisher:∀j,UniformOrdinaryFisher (P j).p)
    (scalar:∀j,HasWindowShellEstimates (P j))
    {m:ℕ} (mp:0<m) (φ:Fin m→(ℝ×ℝ)→ᵇℝ≥0) (comp:∀i,HasCompactSupport (φ i))
    (r:Bool→ℕ→ℝ) (rp:∀j i,0<r j i) (large:∀j,Tendsto (r j) atTop atTop)
    (n:Bool→ℕ→ℕ) (size:∀j,Tendsto (fun i=>(n j i:ℝ)/(r j i)^volumeExponent) atTop (𝓝 v)) :
    ∃A:ℝ,∀b,Tendsto (fun i=>(r b i)^(armExponent+volumeExponent)*
      markedAtom φ ((P b).p (r b i)) (r b i) (n b i)) atTop (𝓝 A) := by
  let M j i:=(r j i)^volumeExponent
  let u j i k:=(r j i)^(armExponent+volumeExponent)*markedAtom φ ((P j).p (r j i)) (r j i) k
  have pos (j:Bool) (i:ℕ):0<M j i:=Real.rpow_pos_of_pos (rp j i) _
  have gr (j:Bool):Tendsto (M j) atTop atTop:=(tendsto_rpow_atTop volumeExponent_pos).comp (large j)
  apply Shape.common_scaled_atoms_of_tents vp M u n pos gr
  · apply Shape.two_path_atom_modulus vp M u n pos gr size
    intro j ε ep
    obtain ⟨d,dp,H⟩:=marked_atom_equicontinuity P good sides j (fisher j) (scalar j)
      (half_pos vp) (show 0≤2*v by positivity) mp φ comp ε ep
    exact ⟨d,dp,(large j).eventually H⟩
  · intro ρ hp small
    obtain ⟨A,H⟩:=true_marked_tent_limits P tail good φ vp hp small
    exact ⟨A,fun j=>(H j).comp (large j)⟩

#print axioms two_paths_true_marked_atom
end KiwiLean.R404.Triangular
end
