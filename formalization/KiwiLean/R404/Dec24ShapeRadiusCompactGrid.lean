import KiwiLean.R404.Dec24ShapeTailArithmetic
import KiwiLean.R404.TriangularDyadicDecomposition
import Mathlib.Probability.ConditionalProbability
/-! Read the *actual* exact-population conditional tail at arbitrary
real radii and lift bounds on 4s-windows to all positive real scales. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory
def conditionedRadius (p:Set.Icc (0:ℝ) 1)(n:ℕ)(x:ℝ):ℝ :=
  ((siteLaw p)[| {ω:Config|clusterVolume ω=(n:ℕ∞)}]).real {ω|ENNReal.ofReal x≤clusterRadius ω}
theorem conditioned_antitone (p:Set.Icc (0:ℝ) 1)(n:ℕ):Antitone (conditionedRadius p n):=by
  intro x y le
  exact measureReal_mono (fun ω (hy:ENNReal.ofReal y≤clusterRadius ω)=>(ENNReal.ofReal_le_ofReal le).trans hy)
def GridTail (Λ u v:ℝ):Prop := ∃C:ℝ,0≤C ∧ ∀ᶠ s:ℕ in atTop,
  ∀p:Set.Icc (0:ℝ) 1, |(p:ℝ)-1/2| * ((4*s:ℕ):ℝ)^(3/4:ℝ)≤Λ → ∀n:ℕ,
    u*((4*s:ℕ):ℝ)^volumeExponent≤n→(n:ℝ)≤v*((4*s:ℕ):ℝ)^volumeExponent → ∀K:ℝ,1≤K→
      conditionedRadius p n (K*((4*s:ℕ):ℝ))≤C*Real.exp (-(shapeRate/2*K))
def CompactRadiusTail (Λ u v:ℝ):Prop := ∃C:ℝ,0≤C ∧ ∀ᶠ R:ℝ in atTop,
  ∀p:Set.Icc (0:ℝ) 1, |(p:ℝ)-1/2| * R^(3/4:ℝ)≤Λ → ∀n:ℕ,
    u*R^volumeExponent≤n→(n:ℝ)≤v*R^volumeExponent → ∀K:ℝ,1≤K→
      conditionedRadius p n (K*R)≤C*Real.exp (-(shapeRate/2*K))
theorem compact_of_grid {Λ u v:ℝ}(up:0≤u)(vp:0≤v)
    (base:GridTail Λ u (v*2^volumeExponent)):CompactRadiusTail Λ u v:=by
  obtain ⟨C,c,bb⟩:=base
  obtain ⟨N,ok⟩:=eventually_atTop.mp bb
  refine ⟨C,c,?_⟩
  filter_upwards [eventually_ge_atTop (max 8 (4*(N:ℝ)))] with R lo p band n nlo nhi K kp
  let s:=⌊R/4⌋₊
  let r:ℝ:=((4*s:ℕ):ℝ)
  have eight:8≤R:=(le_max_left _ _).trans lo
  have sch:N≤s:=Nat.le_floor (by have z:4*(N:ℝ)≤R:=(le_max_right _ _).trans lo;linarith)
  have hr:r=4*(s:ℝ):=by simp [r]
  have sr:r≤R:=by have z:(s:ℝ)≤R/4:=Nat.floor_le (by linarith);rw [hr];linarith
  have rR:R≤2*r:=by have z:=Nat.lt_floor_add_one (R/4);rw [hr];dsimp [s];linarith
  have rp:0<r:=by linarith
  have raw:|(p:ℝ)-1/2| * r^(3/4:ℝ)≤Λ:= (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow rp.le sr (by norm_num)) (abs_nonneg _)).trans band
  have lower:u*r^volumeExponent≤n:=(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow rp.le sr volumeExponent_pos.le) up).trans nlo
  have upper:(n:ℝ)≤(v*2^volumeExponent)*r^volumeExponent:=by
    rw [mul_assoc,←Real.mul_rpow (by norm_num) rp.le]
    exact nhi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) rR volumeExponent_pos.le) vp)
  exact (conditioned_antitone p n (mul_le_mul_of_nonneg_left sr (by linarith))).trans (ok s sch p raw n lower upper K kp)
#print axioms compact_of_grid
end KiwiLean.R404.Triangular.Shape
