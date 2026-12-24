import KiwiLean.P6b.ProfileUpper
import KiwiLean.P6b.ColorFactor

/-! P6b §3. Compare the factorial upper bound with the actual
normalizer, including its constant. The same calculation works at a
moving upper threshold and retains the exact scaled entropy gap. -/
namespace KiwiLean.P6b
open Finset Filter KiwiLean.P6a Deletion
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] {t : ℕ} {H : ℝ → ℝ} {p : ℝ}

def colorEntropyGap {W : Type} [Fintype W] (c : W → I) (H : ℝ → ℝ) (q : ℝ) : ℝ :=
  (Fintype.card W : ℝ) * (-(∑ i, partMass c i * Real.log (partMass c i)) - H q)

theorem colorEntropyGap_nonneg [DecidableEq I] {W : Type} [Fintype W] [DecidableEq W]
    [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (h : Scalar.Profile H)
    (c : W → I) (hind : ∀ x y, G.Adj x y → c x ≠ c y)
    {q : ℝ} (hd : density G ≤ q) (hq : q ≤ 1) : 0 ≤ colorEntropyGap c H q := by
  have hpos : 0 < ∑ i, partMass c i ^ 2 := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < partMass c i := by
      by_contra! hh
      have he := sum_nonpos (s := univ) (f := partMass c) (fun j _ ↦ hh j)
      rw [partMass_sum] at he
      exact zero_lt_one.not_ge he
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,mem_univ _,pow_pos hi 2⟩
  have hp := hpos.trans_le (collision_le_of_independent G c hind)
  have he := part_entropy_le G h c hind hpos
  have ha := h.anti ⟨hp,hd.trans hq⟩ ⟨hp.trans_le hd,hq⟩ hd
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [he,ha])

private theorem factor_with_gap {W : Type} [Fintype W] (c : W → I)
    (ht : Fintype.card I = t+1) (H : ℝ → ℝ) {q b : ℝ}
    (hmc : massConstant t (partMass c) ≤ b * prefactor t q) :
    massPrefactor (fun i ↦ (colorPart c i).card) (Fintype.card W) ≤
      b * normalizer (prefactor t) H ((t : ℝ)/2) (Fintype.card W) q *
        Real.exp (-colorEntropyGap c H q) := by
  let n := (Fintype.card W : ℝ)
  let A := n^((t : ℝ)/2)
  let S := ∑ i, partMass c i * Real.log (partMass c i)
  have hA : 0 ≤ A := by unfold A n; positivity
  rw [massPrefactor_factor t ht]
  change massConstant t (partMass c) * A * Real.exp (-n*(-S)) ≤
    b * (prefactor t q * A * Real.exp (-n*H q)) * Real.exp (-(n*(-S-H q)))
  rw [show -n*(-S) = -n*H q + -(n*(-S-H q)) by ring,Real.exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmc hA)
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).trans_eq (by ring)

variable [LinearOrder I] [Nonempty I]
  {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [∀ j, Nonempty (V j)]

/-- The factor left after dividing by the profile normalizer is bounded
by one plus arbitrary slack times exp(-gap). The gap can have either sign
before imposing independence and a density threshold. -/
theorem moving_upper_with_gap
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1)
    (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) (Δ : ℕ → ℕ)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 p))
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ)/Fintype.card (V j)) atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ x, (crossMiss (G j) (c j) x).card ≤ Δ j) :
    ∀ b : ℝ, 1 < b → ∀ᶠ j in atTop,
      gridVolume (G j)/normalizer (prefactor t) H ((t : ℝ)/2) (Fintype.card (V j)) (q j) ≤
        b * Real.exp (-colorEntropyGap (c j) H (q j)) := by
  obtain ⟨hb,hba,_,_,_⟩ := mass_equations ht hl hu
  have hv := (branch_minimizer h ht hl hu i₀ hI).1
  have hmass := tendsto_massConstant t (fun j ↦ partMass (c j)) (branchMass t p i₀) hm
  rw [massConstant_branch t hI p i₀ (hb.trans hba).le hb.le] at hmass
  have hp := prefactor_pos ht hl hu
  intro b hb'
  obtain ⟨a,ha,hab⟩ := exists_between hb'
  have ha' := zero_lt_one.trans ha
  let r := b/a
  have hr : 1 < r := (one_lt_div ha').mpr hab
  have hr' : prefactor t p < r * prefactor t p := lt_mul_of_one_lt_left hp hr
  have hm' := hmass.eventually_lt (((prefactor_continuous t).continuousAt.tendsto.comp hq).const_mul r)
    hr'
  have hg := chamber_mass_upper G c _ Δ hv hn hm hΔ hc a ha
  filter_upwards [hg,hm',hq.eventually (lt_mem_nhds hl),hq.eventually (gt_mem_nhds hu)]
    with j hj hk hjl hju
  let B := normalizer (prefactor t) H ((t : ℝ)/2) (Fintype.card (V j)) (q j)
  let E := Real.exp (-colorEntropyGap (c j) H (q j))
  have hB : 0 < B := mul_pos
    (mul_pos (prefactor_pos ht hjl hju) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.exp_pos _)
  apply (div_le_iff₀ hB).mpr
  have hmj : massConstant t (partMass (c j)) ≤ r * prefactor t (q j) := hk.le
  calc
    gridVolume (G j) ≤ a * (r * B * E) :=
      hj.trans (mul_le_mul_of_nonneg_left (factor_with_gap (c j) hI H hmj) ha'.le)
    _ = a * r * E * B := by ring
    _ = b * E * B := by rw [show a * r = b from mul_div_cancel₀ _ ha'.ne']

theorem threshold_upper_of_independent
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1)
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (c : ∀ j, V j → I) (Δ : ℕ → ℕ)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 p))
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ)/Fintype.card (V j)) atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ x, (crossMiss (G j) (c j) x).card ≤ Δ j)
    (hind : ∀ᶠ j in atTop, ∀ x y, (G j).Adj x y → c j x ≠ c j y)
    (hd : ∀ᶠ j in atTop, density (G j) ≤ q j) :
    ∀ b : ℝ, 1 < b → ∀ᶠ j in atTop,
      gridVolume (G j)/normalizer (prefactor t) H ((t : ℝ)/2) (Fintype.card (V j)) (q j) ≤ b := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hp : p < 1 := hu.trans_le ((div_le_one ht').mpr (Nat.one_le_cast.mpr ht))
  intro b hb
  filter_upwards [moving_upper_with_gap h ht hl hu i₀ hI G c Δ hn hq hm hΔ hc b hb,
    hind,hd,hq.eventually (gt_mem_nhds hp)] with j hj hi hjd hjq
  have he := colorEntropyGap_nonneg (G j) h (c j) hi hjd hjq.le
  have he' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr he)
  exact hj.trans ((mul_le_mul_of_nonneg_left he' (zero_lt_one.trans hb).le).trans_eq (mul_one _))

/-- The graph-density form used to close both localized record cases. -/
theorem graphB_upper_of_independent
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1)
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (c : ∀ j, V j → I) (Δ : ℕ → ℕ)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ)/Fintype.card (V j)) atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ x, (crossMiss (G j) (c j) x).card ≤ Δ j)
    (hind : ∀ᶠ j in atTop, ∀ x y, (G j).Adj x y → c j x ≠ c j y) :
    ∀ b : ℝ, 1 < b → ∀ᶠ j in atTop, gridVolume (G j)/graphB t H (G j) ≤ b :=
  threshold_upper_of_independent h ht hl hu i₀ hI G c Δ hn hx hm hΔ hc hind
    (Eventually.of_forall (fun _ ↦ le_rfl))

#print axioms colorEntropyGap_nonneg
#print axioms moving_upper_with_gap
#print axioms threshold_upper_of_independent
#print axioms graphB_upper_of_independent
end
end KiwiLean.P6b
