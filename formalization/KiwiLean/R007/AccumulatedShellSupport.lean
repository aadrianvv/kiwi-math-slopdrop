import KiwiLean.R007.CountableAssociation
/-! Multiplicative lower support on all of the first finitely many shells.
No independence or disjointness of the sampled Gaussian blocks is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal

theorem accumulated_shell_floor {Ω τ ι : Type} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : τ → Ω → ℝ} (hg : IsGaussianProcess X P)
    (hm : ∀ t,Measurable (X t)) (cen : ∀ t,(∫ w,X t w ∂P)=0)
    (cv : ∀ t u,0≤cov[X t,X u;P]) (t : ι → τ) (j : ι → ℕ) (k : ι → ℝ)
    {p : ℝ} (hp : 0≤p) (H : ∀ n : ℕ,p≤P.real {w|∀ i : {i // j i=n},X (t i) w≤k i}) :
    ∀ n : ℕ,p^n≤P.real {w|∀ i : {i // j i<n},X (t i) w≤k i} := by
  intro n
  induction n with
  | zero =>
    have e : {w|∀ i : {i // j i<0},X (t i) w≤k i} = univ :=
      Set.eq_univ_of_forall (fun _ i=>((Nat.not_lt_zero _) i.property).elim)
    rw [e,pow_zero,probReal_univ]
  | succ n ih =>
    have B := countable_association hg hm cen cv (fun i : {i // j i<n}=>t i)
      (fun i : {i // j i=n}=>t i) (fun i=>k i) (fun i=>k i)
    rw [pow_succ]
    apply (mul_le_mul ih (H n) hp ENNReal.toReal_nonneg).trans
    apply B.trans
    apply measureReal_mono _ (measure_ne_top P _)
    rintro w ⟨hl,hr⟩ i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.property) with z|z
    · exact hl ⟨i.val,z⟩
    · exact hr ⟨i.val,z⟩
#print axioms accumulated_shell_floor
end KiwiLean.R007.Gaussian
