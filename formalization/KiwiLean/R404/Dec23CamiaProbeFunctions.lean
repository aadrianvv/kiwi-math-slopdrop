import KiwiLean.R404.TriangularModel

/-! Elementary continuous truncations and the actual finite Bernoulli cardinality. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open scoped ENNReal NNReal Topology Classical

def tailProbe (h:ℕ) (u:ℝ):ℝ:=min 1 (max 0 ((h:ℝ)*(u-1)))

theorem continuous_tailProbe (h:ℕ):Continuous (tailProbe h):=continuous_const.min (continuous_const.max (continuous_const.mul (continuous_id.sub continuous_const)))

theorem tailProbe_bounds (h:ℕ) (u:ℝ):0≤tailProbe h u ∧ tailProbe h u≤1:=⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem tailProbe_zero {u:ℝ} (h:ℕ) (H:u≤1):tailProbe h u=0:=by
  rw [tailProbe,max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr H)),min_eq_right (by norm_num)]

theorem tailProbe_one {u:ℝ} {h:ℕ} (H:1≤(h:ℝ)*(u-1)):tailProbe h u=1:=min_eq_left (H.trans (le_max_right _ _))

def scaledNativeCard (n:ℕ) (ω:Config):ℝ:=((clusterVolume ω).toNat:ℝ)/(n:ℝ)

theorem measurable_scaledNativeCard (n:ℕ):Measurable (scaledNativeCard n):=
  ((measurable_of_countable (fun z:ℕ∞=>(z.toNat:ℝ))).comp measurable_clusterVolume).div_const _

end KiwiLean.R404.Triangular.RecordCross
end
