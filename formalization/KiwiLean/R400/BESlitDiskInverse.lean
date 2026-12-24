import KiwiLean.R400.BERegularSurjective
import KiwiLean.R400.BECuspCharts
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The upper branch of the inverse reciprocal Joukowski map

On the entire closed upper half-plane there is a unique t in the
closed upper half-disk solving 2t = u(1+t²). The closed graph argument
handles both tips of the slits without choosing a square-root branch.
-/

namespace KiwiLean.R400.BESlitDiskInverse

open Complex Set Metric Function Filter UpperExtremal BERegularSurjective BECuspCharts
open scoped Topology ComplexConjugate

noncomputable section

def cap := {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

private theorem cap_compact : IsCompact cap := by
  have eq : cap = closedBall (0:ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := by
    ext z; simp [cap]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)

private theorem denom {t : ℂ} (h : ‖t‖ < 1) : 1+t^2 ≠ 0 := by
  intro e
  have n : ‖t^2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg t]
  have bad : t^2 = -1 := by linear_combination e
  simp [bad] at n

private theorem solution_interior {u : ℂ} (hu : u ∈ closedUpper) (slit : u ∈ doubleSlit) :
    ∃ t ∈ cap, ‖t‖ < 1 ∧ 2*t = u*(1+t^2) := by
  obtain ⟨t, ht, eq⟩ := reciprocalJoukowski_surjOn slit
  have norm : ‖t‖ < 1 := ht
  have im : 0 ≤ t.im := by
    have e : 0 ≤ u.im := hu
    rw [← eq, reciprocalJoukowski_im,
      le_div_iff₀ (normSq_pos.mpr (denom norm)), zero_mul] at e
    have nz : 0 < 1 - normSq t := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg t]
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left e nz) (by norm_num : (0:ℝ) < 2)
  exact ⟨t, ⟨norm.le, im⟩, norm, (div_eq_iff (denom norm)).mp eq⟩

private theorem solve_unique {u s t : ℂ} (hs : s ∈ cap) (ht : t ∈ cap)
    (es : 2*s = u*(1+s^2)) (et : 2*t = u*(1+t^2)) : s = t := by
  have prod : (s-t)*(1-s*t) = 0 := by
    linear_combination (1+t^2)/2*es - (1+s^2)/2*et
  rcases mul_eq_zero.mp prod with eq | eq
  · exact sub_eq_zero.mp eq
  have st : s*t = 1 := (sub_eq_zero.mp eq).symm
  have ns : ‖s‖ = 1 := by
    have h := congrArg norm st
    rw [norm_mul, norm_one] at h
    exact le_antisymm hs.1 (by nlinarith [ht.1, norm_nonneg s])
  have ct : conj s = t := by
    have nz := norm_ne_zero_iff.mp (show ‖s‖ ≠ 0 by rw [ns]; exact one_ne_zero)
    apply mul_left_cancel₀ nz
    rw [mul_conj', ns, st]
    norm_num
  have real : s.im = 0 := by
    have ti := ht.2
    rw [← ct, conj_im] at ti
    exact le_antisymm (by linarith) hs.2
  exact (conj_eq_iff_im.mpr real).symm.trans ct

private theorem unit_identity {t : ℂ} (unit : ‖t‖ = 1) :
    1+t^2 = 2*t*(t.re:ℂ) := by
  have abs : t * conj t = 1 := by rw [mul_conj', unit]; norm_num
  have real := Complex.add_conj t
  push_cast at real
  linear_combination t*real - abs

private theorem solution_boundary {u : ℂ} (hr : u.im = 0) (large : 1 ≤ |u.re|) :
    ∃ t ∈ cap, 2*t = u*(1+t^2) ∧ ‖t‖ = 1 ∧ t.re = u.re⁻¹ := by
  let x := u.re⁻¹
  have h : |x| ≤ 1 := by
    rw [show x = u.re⁻¹ from rfl, abs_inv]
    exact inv_le_one_of_one_le₀ large
  let t : ℂ := ⟨x, Real.sqrt (1-x^2)⟩
  have unit : ‖t‖ = 1 := by
    have sq : ‖t‖^2 = 1 := by
      rw [Complex.sq_norm, normSq_apply]
      have r : 0 ≤ 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
      change x*x + Real.sqrt (1-x^2)*Real.sqrt (1-x^2) = 1
      rw [← pow_two (Real.sqrt _), Real.sq_sqrt r]
      ring
    nlinarith [norm_nonneg t]
  refine ⟨t, ⟨unit.le, Real.sqrt_nonneg _⟩, ?_, unit, rfl⟩
  have nz : u.re ≠ 0 := abs_pos.mp (zero_lt_one.trans_le large)
  have real : u = (u.re:ℂ) := Complex.ext rfl hr
  have val : u*(t.re:ℂ) = 1 := by
    change u*(u.re⁻¹:ℝ) = 1
    conv_lhs => lhs; rw [real]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ nz, ofReal_one]
  rw [unit_identity unit, mul_left_comm, val, mul_one]

private theorem root_exists {u : ℂ} (hu : u ∈ closedUpper) : ∃ t ∈ cap, 2*t = u*(1+t^2) := by
  by_cases slit : u ∈ doubleSlit
  · obtain ⟨t, ht, _, e⟩ := solution_interior hu slit
    exact ⟨t, ht, e⟩
  · have hr : u.im = 0 := by by_contra h; exact slit (Or.inl h)
    have large : 1 ≤ |u.re| := le_of_not_gt fun h => slit (Or.inr (abs_lt.mp h))
    obtain ⟨t, ht, e, _⟩ := solution_boundary hr large
    exact ⟨t, ht, e⟩

open Classical in
def branch (u : ℂ) : ℂ := if h : u ∈ closedUpper then (root_exists h).choose else 0

private theorem branch_spec {u : ℂ} (hu : u ∈ closedUpper) :
    branch u ∈ cap ∧ 2*branch u = u*(1+(branch u)^2) := by
  unfold branch
  rw [dite_eq_left hu]
  exact (root_exists hu).choose_spec

theorem norm_branch_le {u : ℂ} (hu : u ∈ closedUpper) : ‖branch u‖ ≤ 1 :=
  (branch_spec hu).1.1

theorem branch_unique {t u : ℂ} (hu : u ∈ closedUpper) (ht : t ∈ cap)
    (eq : 2*t = u*(1+t^2)) : branch u = t :=
  solve_unique (branch_spec hu).1 ht (branch_spec hu).2 eq

theorem branch_continuous : ContinuousOn branch closedUpper := by
  let _ : CompactSpace cap := isCompact_iff_compactSpace.mp cap_compact
  let g : closedUpper → cap := fun u => ⟨branch u, (branch_spec u.2).1⟩
  have graph : g.graph = {p : closedUpper × cap | 2*(p.2:ℂ) = (p.1:ℂ)*(1+(p.2:ℂ)^2)} := by
    ext p
    change g p.1 = p.2 ↔ _
    constructor
    · intro h
      have e : branch p.1 = (p.2:ℂ) := congrArg Subtype.val h
      change 2*(p.2:ℂ) = (p.1:ℂ)*(1+(p.2:ℂ)^2)
      rw [← e]
      exact (branch_spec p.1.2).2
    · intro eq
      exact Subtype.ext (branch_unique p.1.2 p.2.2 eq)
  have cg : Continuous g := continuous_of_isClosed_graph (by
    rw [graph]
    apply isClosed_eq <;> fun_prop)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp cg)

theorem branch_boundary {u : ℂ} (hr : u.im = 0) (large : 1 ≤ |u.re|) :
    ‖branch u‖ = 1 ∧ (branch u).re = u.re⁻¹ := by
  obtain ⟨t, ht, e, good⟩ := solution_boundary hr large
  rwa [branch_unique (show u ∈ closedUpper from hr.ge) ht e]

theorem branch_interior {u : ℂ} (hu : u ∈ closedUpper) (slit : u ∈ doubleSlit) :
    ‖branch u‖ < 1 ∧ reciprocalJoukowski (branch u) = u := by
  obtain ⟨t, ht, h, e⟩ := solution_interior hu slit
  rw [branch_unique hu ht e]
  exact ⟨h, (div_eq_iff (denom h)).mpr e⟩

theorem branch_real {u : ℂ} (hr : u.im = 0) (lo : -1 ≤ u.re) (hi : u.re ≤ 1) :
    (branch u).im = 0 := by
  rcases (abs_le.mpr ⟨lo, hi⟩).eq_or_lt with eq | lt
  · obtain ⟨norm, re⟩ := branch_boundary hr eq.ge
    have mag : |(branch u).re| = 1 := by rw [re, abs_inv, eq, inv_one]
    have e : (branch u).re^2 = (1:ℝ)^2 := by rw [← sq_abs, mag]
    have q : ‖branch u‖^2 = 1 := by rw [norm, one_pow]
    rw [Complex.sq_norm, normSq_apply] at q
    nlinarith
  · obtain ⟨n, e⟩ := branch_interior (show u ∈ closedUpper from hr.ge)
      (Or.inr (abs_lt.mp lt))
    have y : (reciprocalJoukowski (branch u)).im = 0 := by rw [e, hr]
    rw [reciprocalJoukowski_im, div_eq_zero_iff, or_iff_left
      (normSq_pos.mpr (denom n)).ne'] at y
    have pos : 0 < 1 - normSq (branch u) := by
      rw [← Complex.sq_norm]; nlinarith [norm_nonneg (branch u)]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp y).resolve_right pos.ne')).resolve_left (by norm_num)

theorem branch_analytic {u : ℂ} (hu : 0 < u.im) : AnalyticAt ℂ branch u := by
  have member : u ∈ doubleSlit := Or.inl hu.ne'
  obtain ⟨h, e⟩ := branch_interior hu.le member
  have a : AnalyticAt ℂ reciprocalJoukowski (branch u) := by
    unfold reciprocalJoukowski
    exact (analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.add (analyticAt_id.pow 2)) (denom h)
  let k := a.hasStrictDerivAt.localInverse _ _ _ (deriv_reciprocalJoukowski_ne_zero h)
  have ak : AnalyticAt ℂ k u := by
    have v : AnalyticAt ℂ k (reciprocalJoukowski (branch u)) :=
      a.analyticAt_localInverse (deriv_reciprocalJoukowski_ne_zero h)
    rwa [e] at v
  have op : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const continuous_im
  have c := branch_continuous.continuousAt
    (mem_of_superset (op.mem_nhds hu) (show {v : ℂ | 0 < v.im} ⊆ closedUpper from fun w hv => (show 0 ≤ w.im from (show 0 < w.im from hv).le)))
  have inv : ∀ᶠ z in 𝓝 (branch u), k (reciprocalJoukowski z) = z :=
    HasStrictDerivAt.eventually_left_inverse ..
  apply ak.congr
  filter_upwards [c.eventually inv, op.mem_nhds hu] with v hv hp
  have back := (branch_interior (show v ∈ closedUpper from le_of_lt hp)
    (Or.inl (ne_of_gt hp))).2
  rwa [back] at hv

end
end KiwiLean.R400.BESlitDiskInverse
