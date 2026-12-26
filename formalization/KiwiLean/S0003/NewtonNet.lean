import KiwiLean.S0003.NewtonOffsetUnion
import KiwiLean.S0003.NewtonShape

/-! A finite angular approximation valid simultaneously for all
finite clusters. Round the centers to a common finite net and
remember only the subset of rounded centers. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open Polar

variable {d : ℕ}

def template (T : Finset (Space d)) (n : T.Nonempty) (ζ : ℝ) (x : Space d) :=
  T.sup' n (fun z => ⟪x,z⟫) - ζ

lemma template_regular (T : Finset (Space d)) (n : T.Nonempty) (ζ : ℝ) :
    Regular (template T n ζ) := by
  let K := T.sup' n (fun z => ‖z‖)
  have L (z) (e : z ∈ T) : ‖z‖ ≤ K := Finset.le_sup' (fun y => ‖y‖) e
  have P (x y : Space d) : T.sup' n (fun z => ⟪x,z⟫) ≤ K * ‖x-y‖ + T.sup' n (fun z => ⟪y,z⟫) := by
    apply Finset.sup'_le
    intro z e
    have H := (abs_real_inner_le_norm (x-y) z).trans (mul_le_mul_of_nonneg_left (L z e)
      (norm_nonneg _))
    rw [inner_sub_left,mul_comm] at H
    have U : ⟪y,z⟫ ≤ T.sup' n (fun a => ⟪y,a⟫) := Finset.le_sup' _ e
    linarith [(abs_le.mp H).2]
  obtain ⟨z,e⟩ := n
  refine ⟨K,(norm_nonneg _).trans (L z e),fun x y => ?_⟩
  have F := P y x
  rw [norm_sub_rev] at F
  unfold template
  exact abs_le.mpr ⟨by linarith, by linarith [P x y]⟩

def approximates (A : Chart d) (Y : Finset (Coord d)) (h : Space d → ℝ) (ζ ρ : ℝ) :=
  ∀ x : Space d, ‖x‖ ≤ 2 →
    (∀ y ∈ cluster Y, ⟪x,embed (A y)⟫ - ζ ≤ h x + 2*ρ) ∧
    ∃ y ∈ cluster Y, h x ≤ ⟪x,embed (A y)⟫ - ζ + 2*ρ

theorem finite_templates (d : ℕ) (B ζ : ℝ) {ρ : ℝ} (p : 0 < ρ) :
    ∃ L : Finset (Finset (Space d)), ∀ (A : Chart d) (Y : Finset (Coord d)),
      (∀ y ∈ cluster Y, ‖embed (A y)‖ ≤ B) →
      ∃ T ∈ L, ∃ n : T.Nonempty, approximates A Y (template T n ζ) ζ ρ := by
  classical
  obtain ⟨N,_,f,c⟩ := (isCompact_closedBall (0 : Space d) B).finite_cover_balls p
  refine ⟨f.toFinset.powerset,?_⟩
  intro A Y b
  have U (y : Coord d) (e : y ∈ cluster Y) : ∃ z ∈ N, dist (embed (A y)) z < ρ := by
    have H : embed (A y) ∈ Metric.closedBall (0 : Space d) B :=
      Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact b y e)
    obtain ⟨z,l,m⟩ := mem_iUnion₂.mp (c H)
    exact ⟨z,l,Metric.mem_ball.mp m⟩
  choose! g l D using U
  let T := (cluster Y).image g
  have sub : T ⊆ f.toFinset := by
    intro z h
    obtain ⟨y,e,rfl⟩ := Finset.mem_image.mp h
    exact f.mem_toFinset.mpr (l y e)
  have n : T.Nonempty := (Finset.insert_nonempty _ _).image g
  refine ⟨T,Finset.mem_powerset.mpr sub,n,?_⟩
  intro x X
  have E (y) (e : y ∈ cluster Y) : |⟪x,embed (A y)⟫-⟪x,g y⟫| ≤ 2*ρ := by
    rw [← inner_sub_right]
    have J := D y e
    rw [dist_eq_norm] at J
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul X J.le (norm_nonneg _) (by norm_num))
  constructor
  · intro y e
    have H : ⟪x,g y⟫ ≤ T.sup' n (fun z => ⟪x,z⟫) :=
      Finset.le_sup' (fun z => ⟪x,z⟫) (Finset.mem_image_of_mem _ e)
    unfold template
    linarith [(abs_le.mp (E y e)).2]
  · obtain ⟨z,e,m⟩ := Finset.exists_mem_eq_sup' n (fun z => ⟪x,z⟫)
    obtain ⟨y,k,rfl⟩ := Finset.mem_image.mp e
    refine ⟨y,k,?_⟩
    unfold template
    linarith [(abs_le.mp (E y k)).1]

end Newton
end KiwiLean.S0003
