import KiwiLean.R007.BallotCuts

/-! # Harris gluing with the full graphical margin and a terminal surplus -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier
open scoped ENNReal NNReal Classical Topology

variable {d K H : ℕ} {M η x y : ℝ}

def fullCuts (d : ℕ) (y : ℝ) : Set (ArrayPair d) :=
  {v | (∀ k : ℕ, k ≤ d → (k:ℝ) ≤ raw v k) ∧ y ≤ raw v d}

theorem buffered_increasing (hM : 0 < M) : Increasing (bufferedCuts M η d K H) := by
  intro u v ha hb hu k hk hh
  apply (hu k hk hh).trans
  apply div_le_div_of_nonneg_right _ hM.le
  have hm {a b : Fin d → ℕ} (h : a ≤ b) : cappedMass k a ≤ cappedMass k b :=
    sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)
  exact sub_le_sub (by exact_mod_cast hm hb) (by exact_mod_cast hm ha)

theorem collect (hM : 0 < M) (hK : 0 < K) (hk : K ≤ H) (hh : H ≤ d)
    (hx : 2 ≤ x) (h1 : 2*x*K ≤ η*M*√(K:ℝ))
    (hy : (d:ℝ) ≤ y) (h2 : 2*y ≤ η*M*√(H:ℝ)) :
    bufferedCuts M η d K H ∩ ballot (early K) x ∩ ballot (late H) y ⊆ fullCuts d y := by
  rintro v ⟨⟨hc,he⟩,hl⟩
  have center (k : ℕ) (hk : K ≤ k) (hh : k ≤ H) : η*M*√(k:ℝ) ≤ raw v k := by
    have hu := (le_div_iff₀ hM).mp (hc k hk hh)
    exact le_trans (le_of_eq (by ring)) hu
  have pos : 0 < H := hK.trans_le hk
  have hy' : (H:ℝ) ≤ y := (show (H:ℝ) ≤ d by exact_mod_cast hh).trans hy
  have hl' (k : ℕ) (h : H ≤ k) : y ≤ raw v k :=
    le_trans (by linarith only [h2,center H hk le_rfl]) (late_bound h hl)
  refine ⟨fun k hd => ?_,hl' d hh⟩
  rcases le_or_gt H k with h|h
  · exact (show (k:ℝ) ≤ d by exact_mod_cast hd).trans (hy.trans (hl' k h))
  rcases le_or_gt K k with h'|h'
  · have hs : √(H:ℝ) ≤ η*M := by
      apply le_of_mul_le_mul_right _ (show 0 < √(H:ℝ) by positivity)
      rw [←sq,sq_sqrt (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) H]
    apply le_trans _ (center k h' h.le)
    have h3 := (sqrt_le_sqrt (show (k:ℝ) ≤ H by exact_mod_cast h.le)).trans hs
    simpa only [←sq,sq_sqrt (by positivity : 0 ≤ (k:ℝ))] using
      mul_le_mul_of_nonneg_right h3 (sqrt_nonneg (k:ℝ))
  by_cases hz : k = 0
  · subst k
    simp [raw,cappedMass]
  have hpos : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have ha := mul_le_mul_of_nonneg_left (h1.trans (center K le_rfl hk))
    (by positivity : 0 ≤ (k:ℝ)/K)
  rw [show (k:ℝ)/K * (2*x*K) = 2*x*k by field_simp] at ha
  apply le_trans _ (early_bound h'.le hK he)
  nlinarith only [ha,hpos,hx]

theorem full_price (hM : 0 < M) (hK : 0 < K) (hk : K ≤ H) (hh : H ≤ d)
    (hx : 2 ≤ x) (hx' : x ≤ M*√(K:ℝ)) (h1 : 2*x*K ≤ η*M*√(K:ℝ))
    (hy : (d:ℝ) ≤ y) (hy0 : 2 ≤ y) (hy' : y ≤ M*√(d:ℝ)) (h2 : 2*y ≤ η*M*√(H:ℝ)) :
    let μ := pairLaw (boltzTilt M hM) d
    μ.real (bufferedCuts M η d K H) * (x/(160*(M*√(K:ℝ)))) *
        (y/(160*(M*√(d:ℝ)))) ≤ μ.real (fullCuts d y) := by
  intro μ
  have hp := (hK.trans_le hk).trans_le hh
  have ha : ∀ i : Fin d, early K i ≤ i.val+1 := fun i => by unfold early; split <;> omega
  have hb : ∀ i : Fin d, late H i ≤ i.val+1 := fun _ => Nat.sub_le _ _
  have he := weighted_ballot hM _ ha _ hK (early_support K) hx hx'
  have hl := weighted_ballot hM _ hb _ hp
    ((card_filter_le _ _).trans (by simp)) hy0 hy'
  have h1' := (buffered_increasing (η:=η) (K:=K) (H:=H) (d:=d) hM).harris
    (ballot_increasing (early K) x) (boltzTilt M hM)
  have h2' := ((buffered_increasing (η:=η) (K:=K) (H:=H) (d:=d) hM).inter
    (ballot_increasing (early K) x)).harris (ballot_increasing (late H) y) (boltzTilt M hM)
  apply le_trans _ (h2'.trans (measureReal_mono (collect hM hK hk hh hx h1 hy h2)))
  have hypos := (Nat.cast_nonneg (α:=ℝ) d).trans hy
  exact mul_le_mul ((mul_le_mul_of_nonneg_left he measureReal_nonneg).trans h1') hl
    (by positivity) measureReal_nonneg

#print axioms full_price
end KiwiLean.R007.Switch.Low
