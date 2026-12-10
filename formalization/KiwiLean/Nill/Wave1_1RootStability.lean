import KiwiLean.Nill.Wave1_1RootIntervals
import Mathlib.Analysis.Normed.Group.Constructions

open Polynomial Filter Set
open scoped Polynomial Topology BigOperators
namespace KiwiLean.Wave1_1

private noncomputable def evalArray (d : ℕ) (a : Fin (d+1) → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (d+1)).attach, a ⟨k.val, Finset.mem_range.mp k.property⟩ * x^k.val

private theorem evalArray_continuous (d : ℕ) (x : ℝ) :
    Continuous (fun a => evalArray d a x) := by
  unfold evalArray
  fun_prop

private theorem evalArray_coeff (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) (x : ℝ) :
    evalArray d (fun i => p.coeff i) x = p.eval x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact Finset.sum_attach (Finset.range (d+1)) (fun k : ℕ => p.coeff k * x^k)

private theorem root_of_opposite_endpoints (q : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : q.eval a * q.eval b < 0) : ∃ y ∈ Ioc a b, q.eval y = 0 := by
  rcases mul_neg_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hab.le q.continuous.continuousOn
      (show 0 ∈ Icc (q.eval b) (q.eval a) from ⟨hb.le, ha.le⟩)
    refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, hz.2⟩, he⟩
    intro H
    exact ha.ne' (H ▸ he)
  · obtain ⟨z, hz, he⟩ := intermediate_value_Icc hab.le q.continuous.continuousOn
      (show 0 ∈ Icc (q.eval a) (q.eval b) from ⟨ha.le, hb.le⟩)
    refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, hz.2⟩, he⟩
    intro H
    exact ha.ne (H ▸ he)

/-- A dimension-only coefficient neighborhood of the shifted Eulerian
polynomial preserves positivity and simple nonpositive roots when the
constant coefficient stays zero. -/
theorem eulerian_stability (d : ℕ) (hd : 0 < d) :
    ∃ ε > (0 : ℝ), ∀ p : ℝ[X], p.natDegree ≤ d → p.coeff 0 = 0 →
      (∀ k ≤ d, |p.coeff k - (shiftedEulerian d).coeff k| < ε) →
      (∀ k, 0 < k → k ≤ d → 0 < p.coeff k) ∧ p.roots.card = d ∧
        p.roots.Nodup ∧ 0 ∈ p.roots ∧ ∀ x ∈ p.roots, x ≤ 0 := by
  classical
  obtain ⟨s, h, hs, hh, hE, hdis⟩ := eulerian_negative_root_intervals d hd
  let c : Fin (d+1) → ℝ := fun i => (shiftedEulerian d).coeff i
  have hcoef : ∀ᶠ a in 𝓝 c, ∀ i : Fin (d+1), 0 < i.val → 0 < a i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < i.val
    · have H : 0 < c i := eulerian_coeff_positive d i hi (Nat.lt_succ_iff.mp i.isLt)
      filter_upwards [ContinuousAt.eventually_lt continuousAt_const (continuous_apply i).continuousAt H]
        with a ha _
      exact ha
    · exact Eventually.of_forall (fun a h => False.elim (hi h))
  have hsign : ∀ᶠ a in 𝓝 c, ∀ x ∈ s,
      evalArray d a (x-h) * evalArray d a (x+h) < 0 := by
    apply s.eventually_all.mpr
    intro x hx
    have H : evalArray d c (x-h) * evalArray d c (x+h) < 0 := by
      rw [evalArray_coeff _ _ (eulerian_natDegree d).le,
        evalArray_coeff _ _ (eulerian_natDegree d).le]
      exact (hE x hx).2
    exact ContinuousAt.eventually_lt
      ((evalArray_continuous d (x-h)).mul (evalArray_continuous d (x+h))).continuousAt
      continuousAt_const H
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff_ball.mp (hcoef.and hsign)
  refine ⟨η/2, by positivity, ?_⟩
  intro p hp hp0 hpclose
  let a : Fin (d+1) → ℝ := fun i => p.coeff i
  have ha : a ∈ Metric.ball c η := by
    rw [Metric.mem_ball, dist_eq_norm]
    apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ η/2)).mpr ?_)
      (by linarith)
    intro i
    exact (hpclose i (Nat.lt_succ_iff.mp i.isLt)).le
  obtain ⟨Hcoef, Hsign⟩ := H a ha
  have Hpos (k : ℕ) (hk : 0 < k) (hkd : k ≤ d) : 0 < p.coeff k :=
    Hcoef ⟨k, Nat.lt_succ_of_le hkd⟩ hk
  have Hno : p ≠ 0 := by
    intro he
    have hpd := Hpos d hd le_rfl
    simp [he] at hpd
  have hfind (x : ℝ) (hx : x ∈ s) : ∃ y ∈ Ioc (x-h) (x+h), p.eval y = 0 := by
    apply root_of_opposite_endpoints p (by linarith)
    have hs' := Hsign x hx
    change evalArray d (fun i => p.coeff i) (x-h) *
      evalArray d (fun i => p.coeff i) (x+h) < 0 at hs'
    simpa only [evalArray_coeff _ _ hp] using hs'
  choose y hy hyr using hfind
  let t := s.attach.image (fun i => y i.val i.property)
  have hti : Function.Injective (fun i : s => y i.val i.property) := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hdis _ i.property _ j.property hne)
      (hy _ i.property) (by change y i.val i.property = y j.val j.property at he; rw [he]; exact hy _ j.property)
  have htCard : t.card = s.card := by simp [t, Finset.card_image_of_injective _ hti]
  have htProp (z : ℝ) (hz : z ∈ t) : z < 0 ∧ p.eval z = 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hy _ i.property).2.trans_lt (hE _ i.property).1, hyr _ i.property⟩
  let roots := insert (0 : ℝ) t
  have hcard : roots.card = d := by
    rw [Finset.card_insert_of_notMem (show 0 ∉ t from fun h => lt_irrefl 0 (htProp 0 h).1), htCard, hs]
  have hle : roots.val ≤ p.roots := by
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases hx : x ∈ roots
    · have hval : p.eval x = 0 := by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa only [coeff_zero_eq_eval_zero] using hp0
        · exact (htProp x hx).2
      have H₁ := Multiset.nodup_iff_count_le_one.mp roots.nodup x
      have H₂ := Multiset.count_pos.mpr ((mem_roots Hno).mpr hval : x ∈ p.roots)
      omega
    · rw [Multiset.count_eq_zero.mpr (show x ∉ roots.val from hx)]
      exact Nat.zero_le _
  have he := Multiset.eq_of_le_of_card_le hle (by rw [← Finset.card_def, hcard]; exact (card_roots' p).trans hp)
  rw [← he]
  refine ⟨Hpos, hcard, roots.nodup, Finset.mem_insert_self _ _, ?_⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact le_rfl
  · exact (htProp x hx).1.le

#print axioms eulerian_stability
end KiwiLean.Wave1_1


