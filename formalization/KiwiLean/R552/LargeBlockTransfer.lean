import KiwiLean.R552.ReferenceLog

/-!
# LINEAR §1B: fixed defect at unbounded block count

The proof is entirely on the real axis. The ordered logarithmic
increments force vanishing squared vacancy probabilities by the
two-secant argument, then one coefficient pins the log height.
We get convergence of the whole competing sequence.
-/

set_option autoImplicit false
noncomputable section
open Filter Polynomial
open scoped Nat Topology
namespace KiwiLean.R552.Window

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q d : ℕ} {σ : Multiset ℝ}

structure Representation (G : SimpleGraph V) (q d : ℕ) (σ : Multiset ℝ) : Prop where
  valid : Valid σ
  pos : 0 < (rev G q d).eval 1
  law_eq : rev G q d = C ((rev G q d).eval 1) * law σ

def height (G : SimpleGraph V) (q d : ℕ) := Real.log ((rev G q d).eval 1)

omit [DecidableRel G.Adj] in
lemma representation (hq : 0 < q) (hd : 0 < d) (hn : Fintype.card V = 2*q*d) :
    ∃ σ, Representation G q d σ := by
  obtain ⟨s,hv,hp,he⟩ := reversed_law G (Nat.mul_pos hq hd)
    (by rw [hn,Nat.mul_assoc]) (show 0 < (d ! : ℝ)^q by positivity)
  exact ⟨s,hv,hp,he⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma represented_gap (hq : 0 < q) (hd : 0 < d) (hn : Fintype.card V = 2*q*d)
    (h : Representation G q d σ) {T : ℝ} (ht : 0 ≤ T) :
    Real.log ((reference q d).eval (1+T)) - (height G q d + growth σ T) =
      logDiscrepancy G q d ((q:ℝ)*d/(1+T)) := by
  rw [← model_gap G hq hd hn (show 0 < 1+T by positivity)]
  have he : (rev G q d).eval (1+T) = (rev G q d).eval 1 * (law σ).eval (1+T) := by
    conv_lhs => rw [h.law_eq,eval_mul,eval_C]
  rw [he,Real.log_mul h.pos.ne' (law_pos h.valid ht).ne']
  rfl

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma represented_coeff (hd : 0 < d) (h : Representation G q d σ)
    {j : ℕ} (hj : j ≤ q*d)
    (hv : matchingCount (blockGraph q d) (q*d-j) ≤ matchingCount G (q*d-j)) :
    (j ! : ℝ) * ((q.choose j:ℝ)/(q:ℝ)^j) ≤
      (j ! : ℝ) * (Real.exp (height G q d) * (law σ).coeff j) := by
  have hh := competing_coefficient G hd hj hv
  rw [h.law_eq,coeff_C_mul] at hh
  rw [height,Real.exp_log h.pos]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

lemma represented_increment (hq : 0 < q) (hd : 0 < d) (hn : Fintype.card V = 2*q*d)
    (hr : G.IsRegularOfDegree d) (h : Representation G q d σ)
    {T U : ℝ} (ht : 0 ≤ T) (hu : T ≤ U) :
    Real.log ((reference q d).eval (1+U)) - Real.log ((reference q d).eval (1+T)) ≤
      growth σ U - growth σ T := by
  have hu₀ := ht.trans hu
  have hm := logDiscrepancy_mono G hd hn hr
    (show (q:ℝ)*d/(1+U) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
    (show (q:ℝ)*d/(1+T) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_right hu _))
  linarith only [hm,represented_gap G hq hd hn h ht,represented_gap G hq hd hn h hu₀]

end KiwiLean.R552.Window

namespace KiwiLean.R552
open Window

theorem large_block_discrepancy {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    {q d : ℕ → ℕ} {s : ℕ} (G : ∀ n, SimpleGraph (W n)) [∀ n, DecidableRel (G n).Adj]
    (hq : Tendsto q atTop atTop)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hn : ∀ᶠ n in atTop, Fintype.card (W n) = 2*q n*d n)
    (hr : ∀ᶠ n in atTop, (G n).IsRegularOfDegree (d n))
    (hv : ∀ᶠ n in atTop, matchingCount (blockGraph (q n) (d n)) (q n*d n-s) ≤
      matchingCount (G n) (q n*d n-s)) :
    Tendsto (fun n => logDiscrepancy (G n) (q n) (d n) ((q n:ℝ)*d n)) atTop (𝓝 0) := by
  classical
  have hq' := hq.eventually (eventually_gt_atTop 0)
  have he (n : ℕ) : ∃ σ : Multiset ℝ, 0 < q n ∧ 0 < d n ∧ Fintype.card (W n) = 2*q n*d n →
      Representation (G n) (q n) (d n) σ := by
    by_cases h : 0 < q n ∧ 0 < d n ∧ Fintype.card (W n) = 2*q n*d n
    · obtain ⟨σ,hσ⟩ := representation (G n) h.1 h.2.1 h.2.2
      exact ⟨σ,fun _ => hσ⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose σ hσ using he
  have hs : ∀ᶠ n in atTop, Representation (G n) (q n) (d n) (σ n) :=
    (hq'.and (hd.and hn)).mono fun n h => hσ n h
  let F (n : ℕ) (T : ℝ) := Real.log ((reference (q n) (d n)).eval (1+T))
  have hf (T : ℝ) (ht : 0 ≤ T) : Tendsto (fun n => F n T) atTop (𝓝 (1+T)) :=
    reference_limit hq hd (by positivity)
  have hh : Tendsto (fun n => height (G n) (q n) (d n)) atTop (𝓝 1) := by
    refine pin_height (hs.mono fun _ h => h.valid) ((reference_lower_limit s).comp hq)
      (j := s) ?_ hf ?_ ?_
    · filter_upwards [hd,hs,hv,hq.eventually (eventually_ge_atTop s)] with n hd' hs' hv' hl
      exact represented_coeff (G n) hd' hs' (hl.trans (Nat.le_mul_of_pos_right _ hd')) hv'
    · intro T ht
      filter_upwards [hq',hd,hn,hr,hs] with n hq₀ hd' hn' hr' hs'
      exact sub_nonneg.mp ((represented_gap (G n) hq₀ hd' hn' hs' ht).symm ▸
        logDiscrepancy_nonneg (G n) hd' hn' hr' (show 0 ≤ (q n:ℝ)*d n/(1+T) by positivity))
    · intro T U ht hu
      filter_upwards [hq',hd,hn,hr,hs] with n hq₀ hd' hn' hr' hs'
      exact represented_increment (G n) hq₀ hd' hn' hr' hs' ht hu
  have hz := (reference_limit hq hd (z := 1) zero_lt_one).sub hh
  rw [sub_self] at hz
  refine hz.congr' ?_
  filter_upwards [hq',hd,hn] with n hq₀ hd' hn'
  simpa only [div_one,height] using model_gap (G n) hq₀ hd' hn' zero_lt_one

#print axioms large_block_discrepancy
end KiwiLean.R552
