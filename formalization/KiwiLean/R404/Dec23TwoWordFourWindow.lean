import KiwiLean.R404.Dec23GenuineFourOnly
import KiwiLean.R404.Dec23FourArmNecklaces
import KiwiLean.R404.Dec23NolinOneSidedWords
/-! Full physical four-arm window using just the alternating and paired
balanced words at ordinary **subcritical** parameters, with their own
inner cutoffs and constants, real fair disk polychromatic upper order,
and two-sided fair single-arm order. No six-arm or Kesten prior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem opposite_subcritical_from_rotation {ε:ℝ}{w:MixedWord 4}{r:Fin 4}
    (rotate:∀i,(oppositeWord w).val i=w.val (i+r))(h:SubcriticalWord ε w):
    SubcriticalWord ε (oppositeWord w):=by
  obtain ⟨N,G,b⟩:=h
  refine ⟨N,G,?_⟩
  intro s t ns sep p pos low tL
  rw [cyclic_four_weight p s t rotate,cyclic_four_weight critical s t rotate]
  exact b s t ns sep p pos low tL

private theorem compare_pair {ε:ℝ}(hc:SubcriticalWord ε checker)(hp:SubcriticalWord ε paired):
    ∃N:ℕ,∃G:ℝ,1≤N ∧ 1≤G ∧ ∀(w:MixedWord 4), w=checker ∨ w=paired →
    ∀t:ℕ,N+1<t → ∀p:Icc (0:ℝ) 1,NoEarlier ε p t→weight p w N t≤G*weight critical w N t:=by
  have checkerRing:∀i:Fin 4,(oppositeWord checker).val i=checker.val (i+1):=by intro i;fin_cases i <;> rfl
  have pairedRing:∀i:Fin 4,(oppositeWord paired).val i=paired.val (i+2):=by intro i;fin_cases i <;> rfl
  obtain ⟨n,C,A⟩:=two_biases_from_one checker hc (opposite_subcritical_from_rotation checkerRing hc)
  obtain ⟨m,F,B⟩:=two_biases_from_one paired hp (opposite_subcritical_from_rotation pairedRing hp)
  let N:=max 1 (max n m)
  let G:=max 1 (max C F)
  have G1:1≤G:=le_max_left _ _
  refine ⟨N,G,le_max_left _ _,G1,?_⟩
  intro w which t sep p good
  by_cases eq:p=critical
  · subst p;exact le_mul_of_one_le_left measureReal_nonneg G1
  have valid: (t:WithTop ℕ)≤firstSquareLength ε p:=(noEarlier_iff_le_firstSquare ε p t).1 good
  rcases which with rfl|rfl
  · exact (A N t ((le_max_left _ _).trans (le_max_right _ _)) sep p eq valid).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) measureReal_nonneg)
  · exact (B N t ((le_max_right _ _).trans (le_max_right _ _)) sep p eq valid).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) measureReal_nonneg)

theorem conditional_four_from_two_necklaces {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D){ε:ℝ}(hc:SubcriticalWord ε checker)(hp:SubcriticalWord ε paired):
    ∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t→∀p:Icc (0:ℝ) 1,NoEarlier ε p t→∀x:Site,
       (siteLaw p).real {ω|Pivotal.FourBox ω x t}≤U*(t:ℝ)^(-(5/4:ℝ)):=by
  obtain ⟨N,G,N1,G1,compare⟩:=compare_pair hc hp
  obtain ⟨K,_K1,F⟩:=polychromatic_four_at_each_start disks raw N
  have G0:=zero_le_one.trans G1
  let a:ℝ:=(N:ℝ)+1
  have a1:1≤a:=by dsimp only [a];linarith only [Nat.cast_nonneg (α:=ℝ) N]
  let U:=max (a^(5/4:ℝ)) (2*G*K)
  refine ⟨U,(Real.one_le_rpow a1 (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _),?_⟩
  intro t t1 p good x
  have pt:0<(t:ℝ):=by exact_mod_cast t1
  by_cases large:N+1<t
  · have h(w:MixedWord 4)(which:w=checker ∨ w=paired):weight p w N t≤G*(K*(t:ℝ)^(-(5/4:ℝ))):=by
      apply (compare w which t large p good).trans
      apply mul_le_mul_of_nonneg_left _ G0
      rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
      exact F w t t1
    let A:=relaxedEvent checker N t
    let E:=relaxedEvent paired N t
    have q:(siteLaw p).real {ω|Pivotal.FourBox ω x t} ≤ (siteLaw p).real (A∪E):=by
      exact (measureReal_mono (μ:=siteLaw p) (two_patterns_of_four N1 large x) (measure_ne_top _ _)).trans_eq
        (PhysicalArm.prob_preimage p x ((relaxed_measurable checker N t).union (relaxed_measurable paired N t)))
    have total:=q.trans (measureReal_union_le A E)
    have h₁:=h checker (Or.inl rfl)
    have h₂:=h paired (Or.inr rfl)
    calc _≤weight p checker N t+weight p paired N t:=total
         _≤(2*G*K)*(t:ℝ)^(-(5/4:ℝ)):=by linarith only [h₁,h₂]
         _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
    refine (mul_le_of_le_one_left (by positivity) measureReal_le_one).trans ?_
    apply (Real.rpow_le_rpow pt.le _ (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _)
    dsimp only [a];exact_mod_cast (show t≤N+1 by omega)

theorem four_window_from_two_subcritical_words {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D){ε:ℝ}(eps:ε<1/2)(hc:SubcriticalWord ε checker)(hp:SubcriticalWord ε paired)
    {a U:ℝ}(ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤U):
    ∃b:ℝ,0<b ∧ (∃K:ℝ,1≤K ∧ Clock.Window b K) ∧
      ∀(p:Icc (0:ℝ) 1)(t:ℕ),|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1):=by
  obtain ⟨K,K1,box⟩:=conditional_four_from_two_necklaces disks raw hc hp
  obtain ⟨M,C,M0,Cp,diff⟩:=square_russo_of_onearm_order ap one K K1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp diff box
  exact ⟨b,bp,⟨K,K1,fun t tp p small=>box t tp p ((good p t small).shrink le_rfl (Nat.le_succ _)) 0⟩,good⟩

#print axioms conditional_four_from_two_necklaces
#print axioms four_window_from_two_subcritical_words
end KiwiLean.R404.Triangular.Nolin