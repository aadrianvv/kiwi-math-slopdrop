import KiwiLean.S0003.AtlasScale

/-! Convert physical Riemann sums to the intensity of the Poisson law.
The mesh label count and discarded-label budget use the same scaling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory Arrangement
open scoped Topology

variable {ι J α Ω : Type*} [Fintype J] [LinearOrder α] [MeasurableSpace Ω]
  {l : Filter ι} {r : ι → ℝ} {d : ℕ} {A c x ζ : ℝ}
  {U : J → Set (Coord d)} {B : J → Coord d → Chart d}
  {E : ι → Experiment α Ω} {g : ι → α → ℝ}

def clusterMean (U : J → Set (Coord d)) (B : J → Coord d → Chart d) (A x ζ c : ℝ) :=
  exp (-x + ((d-2:ℕ):ℝ)*ζ) / A * atlasMass U B c

lemma mass_scale (hd : 0 < d) (ha : 0 < A) (hr : Tendsto r l (𝓝[>] 0)) (cp : 0 < c)
    {v : ι → ℝ} {a : ℝ}
    (quad : Tendsto (fun i => pitch d A (r i) x c ^ d * v i) l (𝓝 a)) (ζ : ℝ) :
    Tendsto (fun i => exp (-corrected d A (r i) x ζ) * v i) l
      (𝓝 (exp (-x + ((d-2:ℕ):ℝ) * ζ) / A * (a / c^d))) := by
  have H := (scale_limit hd ha hr x ζ c).mul quad
  have identity (b : ℝ) : b / c^d * a = b * (a / c^d) := by ring
  rw [identity] at H
  refine H.congr' ?_
  filter_upwards [(pitch_limit hd hr A x cp).eventually self_mem_nhdsWithin] with i hi
  have hp : 0 < pitch d A (r i) x c := hi
  field_simp

theorem experiment_mass (hd : 0 < d) (ha : 0 < A) (hr : Tendsto r l (𝓝[>] 0)) (cp : 0 < c)
    (factor : ∀ᶠ i in l, ∀ j ∈ (E i).grid.sites,
      (E i).weight j = exp (-corrected d A (r i) x ζ) * g i j)
    (quad : Tendsto (fun i => pitch d A (r i) x c ^ d * ∑ j ∈ (E i).grid.sites, g i j) l
      (𝓝 (∑ j, ∫ z in U j, representativeChance c (B j z)))) :
    Tendsto (fun i => (E i).mass) l (𝓝 (clusterMean U B A x ζ c)) := by
  refine (mass_scale hd ha hr cp quad ζ).congr' ?_
  filter_upwards [factor] with i hi
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => (hi j hj).symm

end KiwiLean.S0003
