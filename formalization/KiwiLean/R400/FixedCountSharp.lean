import KiwiLean.R400.FixedCoincidentSharp
import KiwiLean.R400.FixedExactOrders

/-!
# Sharp radius and equality for the full order-counted fixed problem

For an analytic function with one zero and two 1-points counted with
multiplicity, no factorization, variation, or choice of center is an
assumption. The only comparison input is a small analytic normalized
cover. Equality holds precisely for complements of that cover composed
with disk automorphisms. At every minimizing center only a rotation
remains. If the cover is real, the same minimum is attained in the real
class.
-/

namespace KiwiLean.R400.FixedCountSharp

open Complex Set Metric
open scoped ComplexConjugate
open FixedOppositeCover FixedOppositeRemovableLift FixedExactOrders FixedCoincidentSharp
open FixedCenteredFactorTransport FixedPseudohyperbolicCenter FixedCountAttainment
open FixedPseudoradiusReduction

noncomputable section

def Rotated (f h : ℂ → ℂ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ EqOn f (fun z => 1-h (u*z)) unitDisk

def RealOnDisk (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ unitDisk, f (conj z) = conj (f z)

private theorem norm_lt {z : ℂ} (hz : z ∈ unitDisk) : ‖z‖ < 1 := by
  rwa [mem_ball, dist_zero_right] at hz

private theorem disk_mem {z : ℂ} (hz : ‖z‖ < 1) : z ∈ unitDisk := by
  rwa [mem_ball, dist_zero_right]

private theorem unit_data {f : ℂ → ℂ} {a b c : ℂ} (d : Exact f a b c) :
    UnitFactorData f a b c (dslope f a) (dslope (dslope (fun z => f z - 1) b) c) :=
  ⟨d.analytic, norm_lt d.markA, norm_lt d.markB, norm_lt d.markC, d.factors⟩

private theorem markMax_of_rotated {μ : ℝ} {h : ℂ → ℂ} (q : Pair μ h)
    {f U V : ℂ → ℂ} {a b c : ℂ} (d : UnitFactorData f a b c U V)
    (form : Rotated f h) : markMax a b c = μ := by
  obtain ⟨u, unit, eq⟩ := form
  have maps {z : ℂ} (hz : ‖z‖ < 1) : u*z ∈ unitDisk := by
    apply disk_mem
    rwa [norm_mul, unit, one_mul]
  have first : u*a = (μ:ℂ) := by
    apply q.one_only _ (maps d.markA)
    have ea := eq (disk_mem d.markA)
    change f a = 1 - h (u*a) at ea
    rw [d.factors.atZero _ (disk_mem d.markA), sub_self, zero_mul] at ea
    exact (sub_eq_zero.mp ea.symm).symm
  have other {z : ℂ} (hz : ‖z‖ < 1) (mark : z = b ∨ z = c) : u*z = -(μ:ℂ) := by
    apply q.zero_only _ (maps hz)
    have ez := eq (disk_mem hz)
    change f z = 1 - h (u*z) at ez
    have one := d.factors.atOne z (disk_mem hz)
    have prod : (z-b)*(z-c) = 0 := by
      rcases mark with rfl | rfl <;> simp
    rw [prod, zero_mul, ez] at one
    linear_combination -one
  have na := congrArg norm first
  have nb := congrArg norm (other d.markB (.inl rfl))
  have nc := congrArg norm (other d.markC (.inr rfl))
  simp only [norm_neg, norm_mul, unit, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos q.positive] at na nb nc
  rw [markMax, na, nb, nc, max_self, max_self]

variable {μ : ℝ} {h : ℂ → ℂ} (q : Pair μ h) (small : μ < 1 / 39)
  (cover : IsCoveringMap q.restrict)

include q small cover

private theorem centered {f U V : ℂ → ℂ} {a b c : ℂ} (d : UnitFactorData f a b c U V) :
    μ ≤ markMax a b c ∧
    (markMax a b c = μ → b = c ∧ b = -a ∧ ‖a‖ = μ ∧ Rotated f h) := by
  have lower : CoincidentUnitLower μ := coincident_unit_lower q small.le cover
  refine ⟨centered_mark_lower_of_coincident q.positive small lower d, ?_⟩
  intro eq
  have same := coalesced_of_centered_optimal_of_coincident q.positive small lower d eq
  subst c
  exact ⟨rfl, coincident_equality q small.le cover d eq⟩

theorem centered_classification {f : ℂ → ℂ} {a b c : ℂ} (d : Exact f a b c) :
    μ ≤ markMax a b c ∧ (markMax a b c = μ ↔ Rotated f h) := by
  obtain ⟨bound, sharp⟩ := centered q small cover (unit_data d)
  exact ⟨bound, fun eq => (sharp eq).2.2.2, markMax_of_rotated q (unit_data d)⟩

/-- At every optimal center, both 1-points are identical and the moved
marks are antipodes. The holomorphic identity holds on the entire disk. -/
theorem rigidity_at_center {f : ℂ → ℂ} {a b c : ℂ} (d : Exact f a b c)
    {k : ℂ} (hk : k ∈ unitDisk) (attains : centeredMarkMax a b c k = μ) :
    b = c ∧ diskMove k b = -diskMove k a ∧ ‖diskMove k a‖ = μ ∧
      Rotated (fun z => f (diskMove (-k) z)) h := by
  have nk := norm_lt hk
  obtain ⟨same, rest⟩ :=
    (centered q small cover (unit_factor_data_centered (unit_data d) nk)).2 attains
  exact ⟨(diskMove_inverse nk (norm_lt d.markB)).symm.trans
    ((congrArg (diskMove (-k)) same).trans (diskMove_inverse nk (norm_lt d.markC))), rest⟩

/-- The order-counted fixed problem. No coalescence, minimizing center
or analytic unit factors are supplied by the candidate. -/
theorem sharp_radius {f : ℂ → ℂ} {a b c : ℂ} (d : Exact f a b c) :
    μ ≤ pseudoMarkRadius a b c ∧
    (pseudoMarkRadius a b c = μ ↔
      ∃ k ∈ unitDisk, ∃ u : ℂ, ‖u‖ = 1 ∧
        EqOn f (fun z => 1-h (u*diskMove k z)) unitDisk) := by
  obtain ⟨k, hk, minimum, least⟩ := exists_center_attaining_pseudoMarkRadius
    (norm_lt d.markA) (norm_lt d.markB) (norm_lt d.markC)
  have lower := pseudoMarkRadius_lower_of_coincident q.positive small
    (coincident_unit_lower q small.le cover) (unit_data d)
  refine ⟨lower, ?_, ?_⟩
  · intro eq
    obtain ⟨_, _, _, u, unit, form⟩ := rigidity_at_center q small cover d hk (minimum.trans eq)
    refine ⟨k, hk, u, unit, ?_⟩
    intro z hz
    have e := form (disk_mem (diskMove_norm_lt (norm_lt hk) (norm_lt hz)))
    change f (diskMove (-k) (diskMove k z)) = _ at e
    rw [diskMove_inverse (norm_lt hk) (norm_lt hz)] at e
    exact e
  · rintro ⟨w, hw, u, unit, form⟩
    have nw := norm_lt hw
    have neg : ‖-w‖ < 1 := by rwa [norm_neg]
    have moved : Rotated (fun z => f (diskMove (-w) z)) h := by
      refine ⟨u, unit, ?_⟩
      intro z hz
      have e := form (disk_mem (diskMove_norm_lt neg (norm_lt hz)))
      have back := diskMove_inverse neg (norm_lt hz)
      rw [neg_neg] at back
      change f (diskMove (-w) z) = 1 - h (u*diskMove w (diskMove (-w) z)) at e
      rw [back] at e
      exact e
    have upper : centeredMarkMax a b c w = μ :=
      markMax_of_rotated q (unit_factor_data_centered (unit_data d) nw) moved
    exact le_antisymm (minimum.symm.trans_le ((least w hw).trans_eq upper)) lower

theorem extremizers_coalesce {f : ℂ → ℂ} {a b c : ℂ} (d : Exact f a b c)
    (optimum : pseudoMarkRadius a b c = μ) : b = c :=
  coalesced_of_pseudoMarkRadius_eq q.positive small (coincident_unit_lower q small.le cover)
    (unit_data d) optimum

theorem complement_attains : pseudoMarkRadius (μ:ℂ) (-(μ:ℂ)) (-(μ:ℂ)) = μ := by
  apply (sharp_radius q small cover (exact_complement q)).2.mpr
  refine ⟨0, disk_mem (by norm_num), 1, norm_one, ?_⟩
  intro z _
  simp [diskMove_zero_center]

theorem fixed_minimum :
    IsLeast {r : ℝ | ∃ (f : ℂ → ℂ) (a b c : ℂ), Exact f a b c ∧ pseudoMarkRadius a b c = r} μ := by
  refine ⟨⟨_, _, _, _, exact_complement q, complement_attains q small cover⟩, ?_⟩
  rintro _ ⟨f, a, b, c, d, rfl⟩
  exact (sharp_radius q small cover d).1

theorem real_fixed_minimum (real : RealOnDisk h) :
    IsLeast {r : ℝ | ∃ (f : ℂ → ℂ) (a b c : ℂ),
      RealOnDisk f ∧ Exact f a b c ∧ pseudoMarkRadius a b c = r} μ := by
  have symmetry : RealOnDisk (fun z => 1-h z) := by
    intro z hz
    change 1 - h (conj z) = conj (1 - h z)
    rw [real z hz, map_sub, map_one]
  refine ⟨⟨_, _, _, _, symmetry, exact_complement q, complement_attains q small cover⟩, ?_⟩
  rintro _ ⟨f, a, b, c, _, d, rfl⟩
  exact (sharp_radius q small cover d).1

end
end KiwiLean.R400.FixedCountSharp
