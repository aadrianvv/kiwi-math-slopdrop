import KiwiLean.R398.CardyPrimitive

/-!
# Three angular offsets from the tip

Positive order is expressed in decreasing real half-angle cotangents.
The chart is open and the crossing observable is C² throughout it.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

abbrev Triple := Fin 3 → ℝ

def field (z : Triple) : Triple := fun i => cot (z i / 2)
def B (z : Triple) := field z 0
def C (z : Triple) := field z 1
def D (z : Triple) := field z 2

def chart : Set Triple := {z | (∀ i, z i ∈ Ioo (0:ℝ) (2*π)) ∧ D z < C z ∧ C z < B z}

def ratio (z : Triple) := (C z-D z)/(B z-D z)
def Phi (z : Triple) := G (ratio z)
def speed (z : Triple) := ratio z * (C z - B z)/2
def a (z : Triple) := density (ratio z) * speed z
def k (z : Triple) := (B z + C z + D z) / 6
def curvature (z : Triple) := 2 * a z * k z

theorem denom_pos {z : Triple} (hz : z ∈ chart) : 0 < B z-D z :=
  sub_pos.mpr (hz.2.1.trans hz.2.2)

theorem ratio_range {z : Triple} (hz : z ∈ chart) : ratio z ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos (sub_pos.mpr hz.2.1) (denom_pos hz),
    (div_lt_one (denom_pos hz)).mpr (sub_lt_sub_right hz.2.2 _)⟩

theorem a_neg {z : Triple} (hz : z ∈ chart) : a z < 0 := by
  have p := ratio_range hz
  exact mul_neg_of_pos_of_neg (density_pos p)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.1 (sub_neg.mpr hz.2.2)) (by norm_num))

theorem coordinate_smooth {z : Triple} (hz : z ∈ chart) (i : Fin 3) :
    ContDiffAt ℝ 2 (fun t => field t i) z := by
  have q : ContDiffAt ℝ 2 (fun t : Triple => t i / 2) z :=
    (contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) i z).div_const _
  simp only [field,cot_eq_cos_div_sin]
  exact q.cos.div q.sin (Radial.sine_pos (hz.1 i)).ne'

theorem chart_open : IsOpen chart := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have m : ∀ᶠ t : Triple in 𝓝 z, ∀ i, t i ∈ Ioo (0:ℝ) (2*π) :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt
      (isOpen_Ioo.mem_nhds (hz.1 i))
  have b : ContinuousAt B z := (coordinate_smooth hz 0).continuousAt
  have c : ContinuousAt C z := (coordinate_smooth hz 1).continuousAt
  have d : ContinuousAt D z := (coordinate_smooth hz 2).continuousAt
  filter_upwards [m,d.eventually_lt c hz.2.1,c.eventually_lt b hz.2.2] with t u v w
  exact ⟨u,v,w⟩

theorem ratio_smooth {z : Triple} (hz : z ∈ chart) : ContDiffAt ℝ 2 ratio z := by
  have b : ContDiffAt ℝ 2 B z := coordinate_smooth hz 0
  have c : ContDiffAt ℝ 2 C z := coordinate_smooth hz 1
  have d : ContDiffAt ℝ 2 D z := coordinate_smooth hz 2
  exact (c.sub d).div (b.sub d) (denom_pos hz).ne'

theorem Phi_smooth {z : Triple} (hz : z ∈ chart) : ContDiffAt ℝ 2 Phi z :=
  (G_smooth (ratio_range hz)).comp z (ratio_smooth hz)

theorem a_smooth {z : Triple} (hz : z ∈ chart) : ContDiffAt ℝ 1 a z := by
  have b : ContDiffAt ℝ 1 B z := (coordinate_smooth hz 0).of_le (by norm_num)
  have c : ContDiffAt ℝ 1 C z := (coordinate_smooth hz 1).of_le (by norm_num)
  have r : ContDiffAt ℝ 1 ratio z := (ratio_smooth hz).of_le (by norm_num)
  have d : ContDiffAt ℝ 1 density (ratio z) := (kernel_smooth (ratio_range hz)).div_const area
  exact (d.comp z r).mul ((r.mul (c.sub b)).div_const _)

theorem k_smooth {z : Triple} (hz : z ∈ chart) : ContDiffAt ℝ 1 k z := by
  have b : ContDiffAt ℝ 1 B z := (coordinate_smooth hz 0).of_le (by norm_num)
  have c : ContDiffAt ℝ 1 C z := (coordinate_smooth hz 1).of_le (by norm_num)
  have d : ContDiffAt ℝ 1 D z := (coordinate_smooth hz 2).of_le (by norm_num)
  exact ((b.add c).add d).div_const _

theorem curvature_smooth {z : Triple} (hz : z ∈ chart) : ContDiffAt ℝ 1 curvature z :=
  (contDiffAt_const.mul (a_smooth hz)).mul (k_smooth hz)

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
