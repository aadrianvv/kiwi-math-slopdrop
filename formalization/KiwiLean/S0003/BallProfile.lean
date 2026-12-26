import KiwiLean.S0003.BallRise
import KiwiLean.S0003.Isotropic

/-! Exact radial description of a finite union of balls of
common radius r containing a ball at the origin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Polar
open Arrangement

variable {d : ℕ}

def embed (x : Coord d) : Space d := WithLp.toLp 2 x

lemma dot_projection (θ : Direction d) (x : Coord d) :
    normal θ x = ⟪θ.val,embed x⟫ := by
  rw [normal_apply]
  simp [embed,PiLp.inner_apply,mul_comm]

lemma dot_bound (θ : Direction d) (x : Coord d) : |normal θ x| ≤ ‖embed x‖ := by
  rw [dot_projection]
  simpa using abs_real_inner_le_norm θ.val (embed x)

lemma dot_lip (θ φ : Direction d) (x : Coord d) :
    |normal θ x-normal φ x| ≤ dist θ φ * ‖embed x‖ := by
  rw [dot_projection,dot_projection,←inner_sub_left]
  change _ ≤ dist θ.val φ.val * _
  rw [dist_eq_norm]
  exact abs_real_inner_le_norm _ _

def offsetRise (r : ℝ) (x : Coord d) (θ : Direction d) :=
  rise r ‖embed x‖ (normal θ x)

lemma ray_mem {r t : ℝ} (θ : Direction d) {x : Coord d}
    (b : ‖embed x‖ ≤ r) (p : 0 ≤ t) :
    dist (t • θ.val) (embed x) ≤ r ↔ t ≤ r+offsetRise r x θ := by
  have K : 0 ≤ r := (norm_nonneg _).trans b
  rw [dist_eq_norm,←sq_le_sq₀ (norm_nonneg _) K,norm_sub_sq_real,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg p,norm_eq_of_mem_sphere,mul_one,real_inner_smul_left,
    ←mul_assoc (2:ℝ)]
  rw [←dot_projection]
  exact ray_iff (p := normal θ x) (norm_nonneg _) b p

variable (A : Chart d) (Y : Finset (Coord d))

def riseMax (r : ℝ) (θ : Direction d) :=
  (cluster Y).sup' (Finset.insert_nonempty _ _) (fun x => offsetRise r (A x) θ)

def ballUnion (r : ℝ) : Set (Space d) :=
  ⋃ x ∈ cluster Y, Metric.closedBall (embed (A x)) r

theorem ball_ray {r t : ℝ} (θ : Direction d)
    (b : ∀ x ∈ cluster Y, ‖embed (A x)‖ ≤ r) (p : 0 ≤ t) :
    t • θ.val ∈ ballUnion A Y r ↔ t ≤ r + riseMax A Y r θ := by
  rw [ballUnion,mem_iUnion₂,←sub_le_iff_le_add',riseMax,Finset.le_sup'_iff]
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx,sub_le_iff_le_add'.mpr ((ray_mem θ (b x hx) p).mp e)⟩
  rintro ⟨x,hx,e⟩
  exact ⟨x,hx,(ray_mem θ (b x hx) p).mpr (sub_le_iff_le_add'.mp e)⟩

lemma riseMax_cont (r : ℝ) : Continuous (riseMax A Y r) := by
  apply Continuous.finset_sup'_apply
  intro i _
  have K : Continuous (fun θ : Direction d => normal θ (A i)) :=
    normal_cont.clm_apply continuous_const
  unfold offsetRise rise
  exact (K.add (continuous_const.add (K.pow 2)).sqrt).sub continuous_const

variable {B r : ℝ} (b : ∀ x ∈ cluster Y, ‖embed (A x)‖ ≤ B) (v : B ≤ r)

include b v

lemma riseMax_lip (θ φ : Direction d) :
    |riseMax A Y r θ - riseMax A Y r φ| ≤ 2*B * dist θ φ := by
  have H (θ φ : Direction d) : riseMax A Y r θ ≤ 2*B * dist θ φ + riseMax A Y r φ := by
    apply Finset.sup'_le
    intro x hx
    have Q := rise_lip (norm_nonneg _) ((b x hx).trans v) (normal θ (A x)) (normal φ (A x))
    have L := (dot_lip θ φ (A x)).trans (mul_le_mul_of_nonneg_left (b x hx) dist_nonneg)
    have G : offsetRise r (A x) φ ≤ riseMax A Y r φ :=
      Finset.le_sup' (fun y => offsetRise r (A y) φ) hx
    unfold offsetRise at G ⊢
    linarith [(abs_le.mp Q).2]
  have Q := H φ θ
  rw [dist_comm] at Q
  exact abs_le.mpr ⟨by linarith,by linarith [H θ φ]⟩

lemma riseMax_bounds (p : 0 < r) (θ : Direction d) :
    0 ≤ riseMax A Y r θ ∧ riseMax A Y r θ ≤ B ∧
    |riseMax A Y r θ - large Y ((normal θ).comp A)| ≤ B^2/r := by
  have N : 0 ≤ riseMax A Y r θ := by
    have E : offsetRise r (A 0) θ = 0 := by
      simp [offsetRise,embed,rise,Real.sqrt_sq p.le]
    exact E.ge.trans (Finset.le_sup' (fun x => offsetRise r (A x) θ)
      (Finset.mem_insert_self _ _))
  have U : large Y ((normal θ).comp A) ≤ B := by
    apply Finset.sup'_le
    exact fun x hx => (le_abs_self _).trans ((dot_bound θ _).trans (b x hx))
  have K (x : Coord d) (hx : x ∈ cluster Y) :=
    rise_bounds ((b x hx).trans v) (dot_bound θ _) p
  have H : riseMax A Y r θ ≤ large Y ((normal θ).comp A) := by
    apply Finset.sup'_le
    exact fun x hx => (K x hx).2.trans (Finset.le_sup' (fun y => normal θ (A y)) hx)
  refine ⟨N,H.trans U,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr H),neg_sub,sub_le_iff_le_add]
  apply Finset.sup'_le
  intro x hx
  have G : offsetRise r (A x) θ ≤ riseMax A Y r θ :=
    Finset.le_sup' (fun y => offsetRise r (A y) θ) hx
  have L := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (b x hx) 2) p.le
  change normal θ (A x) ≤ _
  unfold offsetRise at G
  linarith [(K x hx).1]

end Polar
end KiwiLean.S0003
