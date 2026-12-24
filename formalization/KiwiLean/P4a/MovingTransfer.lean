import KiwiLean.P4a.MovingLamperti
import KiwiLean.P4a.MovingTraces
import KiwiLean.P4a.MovingTerminal
import KiwiLean.P4a.MovingKernel

/-! Full-block operator and short terminal-vector comparison with
one fixed reference law. The block index can be any nonnegative real.
No extra endpoint killing in the observed event is assumed. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Set Real
open scoped symmDiff
noncomputable section

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {Z : ℝ → Ω → E}
    {X : ℝ → Ω → ℝ} {g : E → ℝ} {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {H ε C : ℝ} [IsProbabilityMeasure μ]

lemma terminal_congr {F G : Ω → E} {A B : Set Ω}
    {hf : Measurable F} {hg : Measurable G} {hl : P.map F = μ} {hl' : P.map G = μ}
    (h : traceLaw P F A = traceLaw P G B) :
    terminal hf hl A = terminal hg hl' B := by
  apply Lp.ext
  refine (terminal_ae hf hl A).trans (EventuallyEq.trans ?_ (terminal_ae hg hl' B).symm)
  exact Eventually.of_forall fun x ↦ by rw [density,density,h]

lemma transition_congr {F G : Ω → E × E} {A B : Set Ω}
    (h : traceLaw P F A = traceLaw P G B) :
    transition P F μ A = transition P G μ B := by
  unfold transition
  congr 1
  funext x
  rw [density,density,h]

def admissible (X : ℝ → Ω → ℝ) (P : Measure Ω) (ε C m s : ℝ) (A : Set Ω) : Prop :=
  ∃ (S : Set ℝ) (b : ℝ → ℝ), observed m s S ∧
    (∀ t ∈ S, |b t| ≤ C * exp (-ε*m)) ∧ A =ᵐ[P] actual X S b

variable [IsProbabilityMeasure P]

theorem block_estimates
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hst : StationaryState Z P) (hz : ∀ t, Measurable (Z t))
    (hl : ∀ t, HasLaw (Z t) μ P) (hg : Measurable g)
    (he : ∀ t, X t =ᵐ[P] g ∘ Z t)
    (hs : SuperDensity (μ.prod μ) (P.map (pair Z 0 1)))
    (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ B a V d : ℝ, 0 < B ∧ 0 < a ∧ 0 < V ∧ 0 < d ∧
      (∀ m : ℝ, 0 ≤ m → ∀ A, admissible X P ε C m 1 A →
        ‖transition P (pair Z m 1) μ A -
          transition P (pair Z 0 1) μ (window Z g (grid 1) 0)‖ ≤ B * exp (-a*m)) ∧
      (∀ m : ℝ, 0 ≤ m → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ A, admissible X P ε C m s A →
        ‖mask (measurableSet_lt hg (measurable_const (a := (0:ℝ))))
          (terminal (hz m) (hl m).map_eq A -
            terminal (hz 0) (hl 0).map_eq (window Z g (grid s) 0))‖ ≤ V * exp (-d*m)) := by
  obtain ⟨L,hL,hdis⟩ := lamperti_decay hJ h₀ h₁ hX (Eventually.of_forall hc) hε hC
  obtain ⟨K,δ,hK,hδ,hb⟩ := transition_bound (P := P) hs
  let r := min ε (H/4)
  have hr : 0 < r := lt_min hε (by positivity)
  refine ⟨K*L^δ,r*δ,√L,r/2,by positivity,by positivity,by positivity,by positivity,?_,?_⟩
  · rintro m hm A ⟨S,b,ho,hb',ha⟩
    have hu := hdis m 1 S b univ hm zero_le_one le_rfl ho (.inl rfl) hb'
    rw [Set.univ_inter] at hu
    rw [transition_congr (traceLaw_congr ha),← transition_congr (fixed_pair hst hz hg he hc m zero_le_one)]
    refine (hb (pair Z m 1) (pair_meas hz _ _) (stationary_pair hst _ _) _ _).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hu hδ.le) hK.le).trans ?_)
    change K * (L * exp (-r*m))^δ ≤ _
    rw [Real.mul_rpow hL.le (exp_pos _).le,← Real.exp_mul,
      show -r*m*δ = -(r*δ)*m by ring, mul_assoc]
  rintro m hm s hsn hsu A ⟨S,b,ho,hb',ha⟩
  have hd := measurableSet_lt hg (measurable_const (a := (0:ℝ)))
  have ht := terminal_jensen (hz m) (hl m).map_eq hd A (level X m s 0)
  rw [terminal_congr (hg := hz 0) (hl' := (hl 0).map_eq) (fixed_single hst hz hg he hc m hsn)] at ht
  have he' : P.real (Z m ⁻¹' {x | g x < 0} ∩ (A ∆ level X m s 0)) ≤ L*exp (-r*m) := by
    refine le_trans (le_of_eq (measureReal_congr ?_))
      (hdis m s S b {ω | X m ω < 0} hm hsn hsu ho (.inr (fun _ hw ↦ hw)) hb')
    filter_upwards [he m,ha] with ω hw hw'
    simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_symmDiff,hw,hw',Function.comp_apply]
  refine le_trans (Real.le_sqrt_of_sq_le (ht.trans he')) ?_
  rw [Real.sqrt_mul hL.le,Real.sqrt_eq_rpow (exp _),← Real.exp_mul,
    show -r*m*(1/2) = -(r/2)*m by ring]

#print axioms terminal_congr
#print axioms transition_congr
#print axioms block_estimates
end
end KiwiLean.P4a.Moving
