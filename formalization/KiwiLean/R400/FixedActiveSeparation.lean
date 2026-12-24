module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite active variation weights

FIXED-COUNTS.md §2, lines 31–46. A feasible right-hand first
variation with every active mark moving strictly inward would make
all marks strictly inside for small positive time. Separate the
real vector space of active radial variations from the positive
orthant, then read and normalize the nonnegative coefficients of
the separating functional. The difficult feasibility construction
of Schiffer variations is not assumed proved.
-/

namespace KiwiLean.R400.FixedActiveSeparation

open Set Filter
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private def positiveOrthant (ι : Type*) : Set (ι → ℝ) :=
  {v | ∀ i, 0 < v i}

private theorem positiveOrthant_open {ι : Type*} [Fintype ι] :
    IsOpen (positiveOrthant ι) := by
  have e : positiveOrthant ι = ⋂ i : ι, {v : ι → ℝ | 0 < v i} := by
    ext v
    simp [positiveOrthant]
  rw [e]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))

private theorem positiveOrthant_convex {ι : Type*} :
    Convex ℝ (positiveOrthant ι) := by
  intro v hv w hw a b ha hb hab i
  change 0 < a*v i + b*w i
  have a' : 0 ≤ a*v i := mul_nonneg ha (hv i).le
  have b' : 0 ≤ b*w i := mul_nonneg hb (hw i).le
  by_cases strict : 0 < a
  · exact add_pos_of_pos_of_nonneg (mul_pos strict (hv i)) b'
  · have bpos : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos a' (mul_pos bpos (hw i))

/-- The strict-positive-orthant alternative over the actual finite
active coordinates. The annihilator uses nonnegative weights of total
mass one, not a signed separating functional. -/
theorem exists_positive_orthant_annihilator {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (ι → ℝ)) (noPositive : ¬ ∃ v ∈ S, ∀ i, 0 < v i) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ v ∈ S, ∑ i, w i * v i = 0 := by
  classical
  have disj : Disjoint (positiveOrthant ι) (S : Set (ι → ℝ)) := by
    rw [Set.disjoint_left]
    intro v hp hv
    exact noPositive ⟨v, hv, hp⟩
  obtain ⟨l, q,lpos,ls⟩ := geometric_hahn_banach_open positiveOrthant_convex
    positiveOrthant_open S.convex disj
  have qnon : q ≤ 0 := by simpa using ls (0:ι→ℝ) S.zero_mem
  have massBefore : l (fun _ : ι => (1:ℝ)) < 0 :=
    (lpos _ (fun _ => zero_lt_one)).trans_le qnon
  have vanish (v : ι → ℝ) (hv : v ∈ S) : l v = 0 := by
    by_contra h
    let t : ℝ := (q-1)/l v
    have hy := ls (t • v) (S.smul_mem t hv)
    rw [map_smul, smul_eq_mul] at hy
    have cancel : t*l v=q-1 := div_mul_cancel₀ _ h
    rw [cancel] at hy
    linarith
  have basis (v : ι → ℝ) : ∑ i : ι, Pi.single i (v i) = v := by
    ext i
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp only [Finset.mem_univ, ite_true]
  have basisCoeff (i : ι) (r : ℝ) : Pi.single i r = r • Pi.single i (1:ℝ) := by
    ext j
    by_cases same : j=i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne same]
  have coords (v : ι → ℝ) : l v = ∑ i : ι, v i * l (Pi.single i 1) := by
    calc
      _ = l (∑ i : ι, Pi.single i (v i)) := congrArg l (basis v).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [basisCoeff i (v i), map_smul, smul_eq_mul]
  have negCoord (i : ι) : l (Pi.single i (1:ℝ)) ≤ 0 := by
    by_contra! gain
    let v1 : ι → ℝ := fun _ => 1
    let t : ℝ := (1-l v1)/l (Pi.single i (1:ℝ))
    have tpos : 0 < t := div_pos (by linarith) gain
    have pos : v1 + t • Pi.single i (1:ℝ) ∈ positiveOrthant ι := by
      intro j
      change 0 < 1+t*(Pi.single i (1:ℝ) : ι → ℝ) j
      by_cases same : j=i
      · subst j
        simp only [Pi.single_eq_same, mul_one]
        linarith
      · simp [Pi.single_eq_of_ne same]
    have kill := lpos _ pos
    rw [map_add,map_smul,smul_eq_mul] at kill
    have cancel : t*l (Pi.single i (1:ℝ))=1-l v1 := div_mul_cancel₀ _ gain.ne'
    rw [cancel] at kill
    linarith
  let d : ℝ := -l (fun _ : ι => (1:ℝ))
  have dpos : 0 < d := neg_pos.mpr massBefore
  let w : ι → ℝ := fun i => -l (Pi.single i (1:ℝ))/d
  have coordinatesNeg (v : ι → ℝ) : ∑ i : ι, -l (Pi.single i (1:ℝ))*v i = -l v := by
    rw [coords v, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  refine ⟨w, fun i => div_nonneg (neg_nonneg.mpr (negCoord i)) dpos.le, ?_, ?_⟩
  · have hp := coordinatesNeg (fun _ : ι => (1:ℝ))
    simp only [mul_one] at hp
    change (∑ i : ι, -l (Pi.single i (1:ℝ))/d) = 1
    rw [← Finset.sum_div, hp, show -l (fun _ : ι => (1:ℝ))=d from rfl, div_self dpos.ne']
  · intro v hv
    calc
      _ = (∑ i : ι, -l (Pi.single i (1:ℝ))*v i)/d := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        unfold w
        ring
      _ = _ := by rw [coordinatesNeg v, vanish v hv, neg_zero, zero_div]

private theorem eventually_strict_right_of_neg_deriv {g : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt g d 0) (neg : d < 0) :
    ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), g t < g 0 := by
  have slope := h.tendsto_slope_zero_right
    (isOpen_Iio.mem_nhds neg)
  filter_upwards [slope, eventually_mem_nhdsWithin] with t hs ht
  have pos : 0 < t := ht
  change t⁻¹ • (g (0+t)-g 0) < 0 at hs
  rw [zero_add, smul_eq_mul] at hs
  exact sub_neg.mp (neg_of_mul_neg_right hs (inv_nonneg.2 pos.le))

/-- A complex displacement −v produces exactly the signed squared
radial derivative used in the active linear space. -/
theorem radial_square_deriv {p : ℝ → ℂ} {z v : ℂ} (start : p 0=z) (unit : ‖z‖=1)
    (move : HasDerivAt p (-v) 0) :
    HasDerivAt (fun t => ‖p t‖^2) (-2*(v/z).re) 0 := by
  apply move.norm_sq.congr_deriv
  rw [start, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  change 2*((-v)*conj z).re = -2*(v/z).re
  rw [neg_mul, Complex.neg_re, div_eq_mul_inv, Complex.inv_eq_conj unit]
  ring

/-- Local minimality rules out any feasible displacement in the open
positive orthant of active radial velocities. Feasible paths and
their right-sided non-improvement are explicit. Inactive marks only
need continuity, whereas active marks need the signed derivative. -/
theorem no_positive_radial_variation {ι : Type*} [Fintype ι]
    (marks : ι → ℂ) (inside : ∀ i, ‖marks i‖≤1)
    (S : Submodule ℝ ({i : ι // ‖marks i‖=1} → ℝ))
    (allowed : (ℝ → ι → ℂ) → Prop)
    (minimum : ∀ p, allowed p → ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), ∃ i, 1 ≤ ‖p t i‖)
    (feasible : ∀ v ∈ S, ∃ p, allowed p ∧ (∀ i, p 0 i=marks i) ∧
      (∀ i, ContinuousAt (fun t => p t i) 0) ∧
      ∀ i : {i : ι // ‖marks i‖=1}, HasDerivAt (fun t => ‖p t i.1‖^2) (-2*v i) 0) :
    ¬ ∃ v ∈ S, ∀ i, 0 < v i := by
  rintro ⟨v, hv, strict⟩
  obtain ⟨p, allowedP, start, cont, dp⟩ := feasible v hv
  have inward (i : ι) : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), ‖p t i‖<1 := by
    by_cases h : ‖marks i‖=1
    · have neg : -2*v ⟨i,h⟩<0 := mul_neg_of_neg_of_pos (by norm_num) (strict ⟨i,h⟩)
      filter_upwards [eventually_strict_right_of_neg_deriv (dp ⟨i,h⟩) neg] with t ht
      change ‖p t i‖^2 < ‖p 0 i‖^2 at ht
      rw [start i,h,one_pow] at ht
      exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).1 ht
    · have small : ‖p 0 i‖<1 := by rw [start i]; exact (inside i).lt_of_ne h
      have near : ∀ᶠ t in nhds (0:ℝ), ‖p t i‖<1 :=
        (cont i).norm (isOpen_Iio.mem_nhds small)
      exact near.filter_mono nhdsWithin_le_nhds
  have cannot : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), False := by
    filter_upwards [minimum p allowedP, eventually_all.2 inward] with t hn hs
    obtain ⟨i, hi⟩ := hn
    exact not_le_of_gt (hs i) hi
  exact cannot.exists.choose_spec

/-- The stationary weights conclusion of the original separation. -/
theorem stationary_active_weights {ι : Type*} [Fintype ι]
    (marks : ι → ℂ) (inside : ∀ i, ‖marks i‖≤1)
    (S : Submodule ℝ ({i : ι // ‖marks i‖=1} → ℝ))
    (allowed : (ℝ → ι → ℂ) → Prop)
    (minimum : ∀ p, allowed p → ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), ∃ i, 1 ≤ ‖p t i‖)
    (feasible : ∀ v ∈ S, ∃ p, allowed p ∧ (∀ i, p 0 i=marks i) ∧
      (∀ i, ContinuousAt (fun t => p t i) 0) ∧
      ∀ i : {i : ι // ‖marks i‖=1}, HasDerivAt (fun t => ‖p t i.1‖^2) (-2*v i) 0) :
    ∃ w : {i : ι // ‖marks i‖=1} → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ v ∈ S, ∑ i, w i * v i = 0 := by
  classical
  exact exists_positive_orthant_annihilator S
    (no_positive_radial_variation marks inside S allowed minimum feasible)

end
end KiwiLean.R400.FixedActiveSeparation
