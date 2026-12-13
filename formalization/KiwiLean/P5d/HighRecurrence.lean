import KiwiLean.P5d.HighExceptional

/-! A finite criterion for an upper bound on the pth moment.
The only probabilistic inputs apart from the walk law are a one-cell
excursion tail and a one-gap orthant bound. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Finset
noncomputable section

variable {d n p M L A B : ℕ} {R β a ε : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → ℕ → VectorD d} {μ : Measure Ω}

omit [MeasurableSpace Ω] in
theorem pay (hB : 0 < B) (hM : 0 < M) (hA : d*(2*L+1) ≤ A)
    (X : Ω → ℕ → VectorD d) (p : ℕ) (R : ℝ) (ω : Ω) :
    (weakLis (B*M) (X ω) : ℝ)^p ≤ bill A B L p M R X ω +
      (X ⁻¹' abnormal B L M R).indicator (fun w ↦ (weakLis (B*M) (X w):ℝ)^p) ω := by
  by_cases hx : ω ∈ X ⁻¹' abnormal B L M R
  · rw [Set.indicator_of_mem hx]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      sum_nonneg fun _ _ ↦ cost_nonneg _ _ _ _ _ _ _)
  rw [Set.indicator_of_notMem hx,add_zero]
  obtain ⟨r,hr,g,hg,w,hw,hgap,hscore⟩ := cover hB hM hA (show X ω ∉ abnormal B L M R from hx)
  have hc : (weakLis (B*M) (X ω):ℝ)^p ≤ cost p M R g w X ω := by
    rw [cost,Set.indicator_of_mem hgap,(groups_iff.mp hg).1,← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hscore) p
  have hh (r : ℕ) (_ : r ∈ range d) :
      0 ≤ ∑ g ∈ groups B L r, ∑ w ∈ windows A B g, cost p M R g w X ω :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ cost_nonneg _ _ _ _ _ _ _
  refine hc.trans (le_trans ?_ (single_le_sum hh hr))
  have allG (t : Finset Span) (_ : t ∈ groups B L r) :
      0 ≤ ∑ v ∈ windows A B t, cost p M R t v X ω :=
    sum_nonneg fun v _ ↦ cost_nonneg p M R t v X ω
  exact le_trans (single_le_sum (fun v _ ↦ cost_nonneg p M R g v X ω) hw)
    (single_le_sum allG hg)

variable [IsProbabilityMeasure μ]

theorem recurrence (h : WalkIID X μ) (hp : 0 < p) (hB : 0 < B) (hM : 0 < M)
    (hA : d*(2*L+1) ≤ A) (hA' : 0 < A) (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (he : μ.real (X ⁻¹' (excursionOK M R)ᶜ) ≤ ε)
    (hc : ∀ n : ℕ, L*M ≤ n → μ.real (X ⁻¹' crosses n R) ≤ β)
    (hbad : B*ε + ((B:ℝ)^2*β)^d ≤ a^2)
    (hsmall : 7*a*(24*(p:ℝ)*B)^p ≤ B)
    (hgood : (2:ℝ)^p*(B:ℝ)^4*β ≤ 1/2)
    (hj : (wordMean weakLis X μ (A*M))^p ≤ moment X μ p (A*M)) :
    moment X μ p (B*M) ≤ 3*(B:ℝ)*moment X μ p (A*M) := by
  have hg (r : ℕ) (g : Finset Span) (hgr : g ∈ groups B L r) :
      μ.real (X ⁻¹' gaps M R g) ≤ β^r := by
    obtain ⟨rfl,hh⟩ := groups_iff.mp hgr
    apply gaps_mass h hh hβ
    intro w hw
    have := hh.large _ hw
    exact hc _ (Nat.mul_le_mul_right M (by omega : L ≤ w.2-(w.1+1)))
  have hb := bill_bound h hp hA' hB hβ hgood hg
  have hs := (abnormal_mass h he hβ (hg d)).trans hbad
  have hh := abnormal_cost h hp hM hB hA' ha hs hsmall hj
  have hi := bill_int (μ := μ) h.measurable hp A B L M R
  have hi' := (moment_integrable (μ := μ) h.measurable hp (B*M)).indicator
    ((abnormal_measurable B L M R).preimage h.measurable)
  refine (integral_mono (moment_integrable h.measurable hp _) (hi.add hi')
    (pay hB hM hA X p R)).trans ?_
  rw [integral_add' hi hi']
  exact (add_le_add hb hh).trans_eq (by ring)

#print axioms recurrence
end
end KiwiLean.P5d.High
