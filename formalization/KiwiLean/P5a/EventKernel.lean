import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact finite-fuel martingale projection. Interleaving any finite
number of intermediate sites, with arbitrary positive distances to the
next two sites, preserves the two-endpoint exit marginal. Revisits and
cycles are allowed. -/
namespace KiwiLean.P5a.Crossing
open Finset Filter
open scoped ENNReal Topology
noncomputable section

/-- Left branch has probability u/(l+u), right branch l/(l+u). -/
def coin {l u : ℝ} (hl : 0 < l) (hu : 0 < u) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal (l/(l+u))
    else ENNReal.ofReal (u/(l+u))) (by
      rw [Fintype.sum_bool]
      change ENNReal.ofReal (l/(l+u)) + ENNReal.ofReal (u/(l+u)) = 1
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_div,
        div_self (by positivity),ENNReal.ofReal_one])

def mix {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (P Q : PMF ℝ) : PMF ℝ :=
  (coin hl hu).bind (fun b ↦ if b then Q else P)

theorem mix_apply {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (P Q : PMF ℝ) (z : ℝ) :
    (mix hl hu P Q z).toReal =
      (u * (P z).toReal + l * (Q z).toReal)/(l+u) := by
  rw [mix,PMF.bind_apply,tsum_fintype,Fintype.sum_bool]
  change (ENNReal.ofReal (l/(l+u)) * Q z + ENNReal.ofReal (u/(l+u)) * P z).toReal = _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Q.apply_ne_top _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.apply_ne_top _)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- A fixed target interval and its finitely many possible event sites.
The neighboring sites need not be consecutive, and can be asymmetric. -/
structure Net where
  a : ℝ
  b : ℝ
  lt : a < b
  G : Finset ℝ
  inside : ∀ x ∈ G, a ≤ x ∧ x ≤ b
  left : ℝ → ℝ
  right : ℝ → ℝ
  move : ∀ x ∈ G, a < x → x < b →
    left x ∈ G ∧ right x ∈ G ∧ left x < x ∧ x < right x

namespace Net
variable (M : Net) {x z : ℝ}

def active (M : Net) (x : ℝ) : Prop := x ∈ M.G ∧ M.a < x ∧ x < M.b

open Classical in
def run : ℕ → ℝ → PMF ℝ
  | 0, x => PMF.pure x
  | n+1, x =>
    if h : M.active x then
      let hm := M.move x h.1 h.2.1 h.2.2
      mix (sub_pos.mpr hm.2.2.1) (sub_pos.mpr hm.2.2.2)
        (run n (M.left x)) (run n (M.right x))
    else PMF.pure x

def atom (x z : ℝ) : ℝ := ((PMF.pure x : PMF ℝ) z).toReal

def exitMass (x z : ℝ) : ℝ :=
  ((M.b-x)*atom M.a z + (x-M.a)*atom M.b z)/(M.b-M.a)

def potential (x : ℝ) : ℝ := 1 + (x-M.a)*(M.b-x)

theorem potential_ge (hx : x ∈ M.G) : 1 ≤ M.potential x :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (M.inside x hx).1)
    (sub_nonneg.mpr (M.inside x hx).2))

theorem atom_range (x z : ℝ) : 0 ≤ atom x z ∧ atom x z ≤ 1 := by
  unfold atom
  rw [PMF.pure_apply]
  split <;> simp

theorem exit_range (hx : x ∈ M.G) (z : ℝ) :
    0 ≤ M.exitMass x z ∧ M.exitMass x z ≤ 1 := by
  have ha := sub_nonneg.mpr (M.inside x hx).1
  have hb := sub_nonneg.mpr (M.inside x hx).2
  have hd := sub_pos.mpr M.lt
  unfold exitMass
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hb (atom_range _ _).1)
    (mul_nonneg ha (atom_range _ _).1)) hd.le,?_⟩
  rw [div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left (atom_range M.a z).2 hb,
    mul_le_mul_of_nonneg_left (atom_range M.b z).2 ha]

theorem endpoint (hx : x ∈ M.G) (h : ¬ M.active x) (z : ℝ) :
    M.exitMass x z = atom x z := by
  have hd := sub_pos.mpr M.lt
  rcases (M.inside x hx).1.eq_or_lt with he | ha
  · rw [← he,exitMass,sub_self,zero_mul,add_zero,mul_div_cancel_left₀ _ hd.ne']
  rcases (M.inside x hx).2.eq_or_lt with he | hb
  · rw [he,exitMass,sub_self,zero_mul,zero_add,mul_div_cancel_left₀ _ hd.ne']
  exact (h ⟨hx,ha,hb⟩).elim

theorem run_step (n : ℕ) (h : M.active x) (z : ℝ) :
    (M.run (n+1) x z).toReal =
      ((M.right x-x) * (M.run n (M.left x) z).toReal +
       (x-M.left x) * (M.run n (M.right x) z).toReal) /
      ((x-M.left x)+(M.right x-x)) := by
  rw [run,dite_eq_left h]
  exact mix_apply _ _ _ _ _

/-- A single contraction factor for all possible transient sites. -/
theorem contraction : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x, M.active x →
    M.potential x - (x-M.left x)*(M.right x-x) ≤ q * M.potential x := by
  classical
  let f (x : ℝ) := (M.potential x - (x-M.left x)*(M.right x-x)) / M.potential x
  let s := insert (0:ℝ) ((M.G.filter M.active).image f)
  have hz : (0:ℝ) ∈ s := mem_insert_self _ _
  have hs : s.Nonempty := ⟨_,hz⟩
  refine ⟨s.max' hs,le_max' _ _ hz,?_,?_⟩
  · rcases mem_insert.mp (max'_mem s hs) with he | hm
    · exact he.trans_lt zero_lt_one
    obtain ⟨y,hy,he⟩ := mem_image.mp hm
    have h := (mem_filter.mp hy).2
    have ho := M.move y h.1 h.2.1 h.2.2
    rw [← he]
    unfold f
    rw [div_lt_one (zero_lt_one.trans_le (M.potential_ge h.1))]
    exact sub_lt_self _ (mul_pos (sub_pos.mpr ho.2.2.1) (sub_pos.mpr ho.2.2.2))
  · intro y hy
    apply (div_le_iff₀ (zero_lt_one.trans_le (M.potential_ge hy.1))).mp
    exact le_max' s (f y) (mem_insert_of_mem (mem_image_of_mem f (mem_filter.mpr ⟨hy.1,hy⟩)))

private theorem weighted_error {l u r f g x y : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hx : |x| ≤ r*f) (hy : |y| ≤ r*g) :
    |(u*x + l*y)/(l+u)| ≤ r*((u*f + l*g)/(l+u)) := by
  rw [abs_div,abs_of_pos (add_pos hl hu),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (add_pos hl hu).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hu,abs_of_pos hl]
  linarith only [mul_le_mul_of_nonneg_left hx hu.le,mul_le_mul_of_nonneg_left hy hl.le]

theorem harmonic (h : M.active x) (z : ℝ) :
    ((M.right x-x)*M.exitMass (M.left x) z +
      (x-M.left x)*M.exitMass (M.right x) z)/((x-M.left x)+(M.right x-x)) =
      M.exitMass x z := by
  have hh := M.move x h.1 h.2.1 h.2.2
  rw [div_eq_iff (add_pos (sub_pos.mpr hh.2.2.1) (sub_pos.mpr hh.2.2.2)).ne']
  unfold exitMass
  ring

theorem drift (h : M.active x) :
    ((M.right x-x)*M.potential (M.left x) +
      (x-M.left x)*M.potential (M.right x))/((x-M.left x)+(M.right x-x)) =
      M.potential x - (x-M.left x)*(M.right x-x) := by
  have hh := M.move x h.1 h.2.1 h.2.2
  rw [div_eq_iff (add_pos (sub_pos.mpr hh.2.2.1) (sub_pos.mpr hh.2.2.2)).ne']
  unfold potential
  ring

theorem run_error {q : ℝ} (hq : 0 ≤ q)
    (hc : ∀ y, M.active y → M.potential y - (y-M.left y)*(M.right y-y) ≤ q * M.potential y)
    (n : ℕ) (hx : x ∈ M.G) (z : ℝ) :
    |(M.run n x z).toReal - M.exitMass x z| ≤ q^n * M.potential x := by
  induction n generalizing x with
  | zero =>
    rw [run,pow_zero,one_mul]
    change |atom x z - M.exitMass x z| ≤ _
    obtain ⟨hl,hu⟩ := atom_range x z
    obtain ⟨hl',hu'⟩ := M.exit_range hx z
    exact (abs_le.mpr ⟨by linarith only [hl,hu'],by linarith only [hu,hl']⟩ :
      |atom x z - M.exitMass x z| ≤ 1).trans (M.potential_ge hx)
  | succ n ih =>
    by_cases h : M.active x
    · obtain ⟨h₁,h₂,hl,hu⟩ := M.move x h.1 h.2.1 h.2.2
      have hh := weighted_error (sub_pos.mpr hl) (sub_pos.mpr hu) (ih h₁) (ih h₂)
      rw [M.drift h] at hh
      refine le_trans ?_ ((hh.trans (mul_le_mul_of_nonneg_left (hc x h)
        (pow_nonneg hq n))).trans_eq (by rw [pow_succ,mul_assoc]))
      rw [M.run_step n h z,← M.harmonic h z]
      apply le_of_eq
      congr 1
      ring
    · rw [run,dite_eq_right h,M.endpoint hx h z]
      change |atom x z - atom x z| ≤ _
      rw [sub_self,abs_zero]
      exact mul_nonneg (pow_nonneg hq _) (zero_le_one.trans (M.potential_ge hx))

/-- The probability of either endpoint is independent of every
intermediate transition. All other masses tend to zero. -/
theorem run_tendsto (hx : x ∈ M.G) (z : ℝ) :
    Tendsto (fun n ↦ (M.run n x z).toReal) atTop (𝓝 (M.exitMass x z)) := by
  obtain ⟨q,hq,hq',hc⟩ := M.contraction
  have hh : Tendsto (fun n : ℕ ↦ q^n * M.potential x) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (M.potential x)
  exact Metric.tendsto_nhds.mpr fun ε hε ↦
    (hh.eventually (gt_mem_nhds hε)).mono fun n hn ↦ by
      rw [Real.dist_eq]
      exact (M.run_error hq hc n hx z).trans_lt hn

/-- Two endpoint masses exhaust the law, not just pointwise convergence
of all transient masses on a potentially growing support. -/
theorem absorption (hx : x ∈ M.G) :
    Tendsto (fun n ↦ (M.run n x M.a).toReal + (M.run n x M.b).toReal) atTop (𝓝 1) := by
  have he : M.exitMass x M.a + M.exitMass x M.b = 1 := by
    have hab := M.lt.ne
    simp only [exitMass,atom,PMF.pure_apply_self,PMF.pure_apply_of_ne _ _ hab,
      PMF.pure_apply_of_ne _ _ hab.symm,ENNReal.toReal_zero,ENNReal.toReal_one,
      mul_zero,mul_one,zero_add,add_zero]
    rw [← add_div,div_eq_iff (sub_pos.mpr M.lt).ne']
    ring
  exact he ▸ ((M.run_tendsto hx M.a).add (M.run_tendsto hx M.b))

end Net
#print axioms Net.run_error
#print axioms Net.run_tendsto
#print axioms Net.absorption
end
end KiwiLean.P5a.Crossing
