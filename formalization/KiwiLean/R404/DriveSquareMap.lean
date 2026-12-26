import KiwiLean.R404.QuadSquareNear

/-! The normalized projection on a dilated rhombus converges
uniformly on compact subsets of the original rhombus. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square

def expand (n : ℕ) (z : ℂ) := ((n:ℝ):ℂ)*z
def scaled (n : ℕ) (z : ℂ) := (charts n).project (expand n z)
def radial (z : ℂ) := limUnder atTop (fun n => scaled n z)

theorem fits {K : Set ℂ} (comp : IsCompact K) (sub : K ⊆ Square.core 1) :
    ∀ᶠ n in atTop, MapsTo (expand n) K (tileRegion (sites n)) := by
  rcases K.eq_empty_or_nonempty with h|ne
  · subst K; exact .of_forall fun _ _ h => h.elim
  have one (b : Bool) : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, |coord b (expand n z)| < n-2 := by
    have cp : Continuous (fun z => |coord b z|) := by
      cases b <;> unfold coord <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
    obtain ⟨x,hx,maximal⟩ := comp.exists_isMaxOn ne cp.continuousOn
    have pos := sub_pos.mpr (sub hx b)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (2/(1-|coord b x|)))] with n big z hz
    rw [expand,coord_scale,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)]
    have le : |coord b z| ≤ |coord b x| := maximal hz
    linarith only [(div_lt_iff₀ pos).mp big,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)]
  filter_upwards [eventually_all.mpr one] with n ok z hz
  exact inner _ (fun b => ok b z hz)

theorem scaled_limit {z : ℂ} (hz : z ∈ Square.core 1) :
    Tendsto (fun n => scaled n z) atTop (𝓝 (radial z)) := by
  have mem : ∀ᶠ n in atTop, expand n z ∈ Square.inside n := by
    filter_upwards [fits isCompact_singleton (singleton_subset_iff.mpr hz)] with n hn
    exact subset_closure (hn (mem_singleton _))
  have lim : Tendsto (fun n => expand n z / (lengthScale n:ℂ)) atTop (𝓝 (2*z)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold expand lengthScale
    push_cast
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  obtain ⟨a,ha⟩ := chart_limit mem lim
  exact tendsto_nhds_limUnder ⟨_,ha⟩

theorem uniform_scaled {K : Set ℂ} (comp : IsCompact K) (sub : K ⊆ Square.core 1) :
    TendstoUniformlyOn scaled radial atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro e ep
  have hp : 0 < e/4 := by positivity
  obtain ⟨d,dp,est⟩ := Square.uniform hp
  have eq : ∀ᶠ n in atTop, ∀ z ∈ K, ∀ w ∈ K, dist z w < d →
      dist (scaled n z) (scaled n w) < e/4 := by
    filter_upwards [fits comp sub,est] with n m h z hz w hw near
    apply h _ (subset_closure (m hz)) _ (subset_closure (m hw))
    rw [expand,expand,dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg n),← dist_eq_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right near.le (Nat.cast_nonneg n)
  obtain ⟨t,tk,ft,cover⟩ := finite_cover_balls_of_compact comp dp
  have pins : ∀ᶠ n in atTop, ∀ x ∈ t, dist (scaled n x) (radial x) < e/4 :=
    (eventually_all_finite ft).mpr fun x hx => Metric.tendsto_nhds.mp
      (scaled_limit (sub (tk hx))) _ hp
  filter_upwards [pins,eq] with n good fine z hz
  obtain ⟨x,hx,near⟩ := mem_iUnion₂.mp (cover hz)
  have old := le_of_tendsto ((scaled_limit (sub hz)).dist (scaled_limit (sub (tk hx))))
    (eq.mono fun _ h => (h _ hz _ (tk hx) near).le)
  have step := fine z hz x (tk hx) near
  rw [dist_comm]
  linarith only [dist_triangle (scaled n z) (scaled n x) (radial x),
    dist_triangle (scaled n z) (radial x) (radial z),step,good x hx,old,
    dist_comm (radial z) (radial x),ep]

#print axioms uniform_scaled

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
