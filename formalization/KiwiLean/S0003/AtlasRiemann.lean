import KiwiLean.S0003.AtlasIntegral
import KiwiLean.S0003.Halo

/-! Quadrature in a finite atlas, including halo labels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ} {ι J : Type*} [Fintype J] {l : Filter ι} [l.IsCountablyGenerated]
    {U : J → Set (Coord d)} {A : J → Coord d → Chart d}
    {h : ι → ℝ} {S : ι → J → Finset (Label d)} {C c : ℝ}

def siteSum (A : J → Coord d → Chart d) (c h : ℝ) (s : J → Finset (Label d)) :=
  ∑ j, ∑ i ∈ s j, representativeChance c (A j (site h i))

theorem atlas_riemann (hd : 3 ≤ d) (cp : 0 < c)
    (R : ∀ j, ChartRegion (U j) (A j)) (e : ∀ j, volume (frontier (U j)) = 0)
    (p : Tendsto h l (𝓝[>] 0)) (r : ∀ᶠ i in l, ∀ j, Halo (U j) (h i) C (S i j)) :
    Tendsto (fun i => h i ^ d * siteSum A c (h i) (S i) / c^d) l (𝓝 (atlasMass U A c)) := by
  have B (j : J) (z : Coord d) : ‖representativeChance c (A j z)‖ ≤ 1 := by
    obtain ⟨a,b⟩ := (test_mem hd c ∅ (A j z)).2
    rw [Real.norm_eq_abs,abs_of_nonneg a]
    exact b
  have H (j : J) := halo_riemann p (s := fun i => S i j) (r.mono fun _ k => k j)
    (R j).compact (e j) (R j).measurable ((R j).regularChance hd cp) (B j)
  unfold atlasMass siteSum
  refine ((tendsto_finsetSum Finset.univ (fun j _ => H j)).div_const (c^d)).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [Finset.mul_sum]

theorem weighted_atlas_limit (hd : 3 ≤ d) (cp : 0 < c)
    (R : ∀ j, ChartRegion (U j) (A j)) (e : ∀ j, volume (frontier (U j)) = 0)
    (p : Tendsto h l (𝓝[>] 0)) (r : ∀ᶠ i in l, ∀ j, Halo (U j) (h i) C (S i j))
    {b : ι → ℝ} {u : ℝ} (q : Tendsto (fun i => b i * c^d / h i ^ d) l (𝓝 u)) :
    Tendsto (fun i => b i * siteSum A c (h i) (S i)) l (𝓝 (u * atlasMass U A c)) := by
  refine (q.mul (atlas_riemann hd cp R e p r)).congr' ?_
  filter_upwards [p.eventually self_mem_nhdsWithin] with i hi
  have hp : 0 < h i := hi
  field_simp

end Arrangement
end KiwiLean.S0003
