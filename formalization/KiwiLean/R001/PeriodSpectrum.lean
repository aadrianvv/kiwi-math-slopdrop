import KiwiLean.R001.FullCharacterization

/-! The exact least-period spectrum for prescribed face indices. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset Polynomial
noncomputable section

def LeastPeriod (f : ℤ → ℚ) (p : ℕ) : Prop :=
  0 < p ∧ ∀ t : ℕ, 0 < t → (Function.Periodic f (t:ℤ) ↔ p ∣ t)

theorem periodic_nat_multiple {A : Type*} {f : ℤ → A} {p t : ℕ}
    (h : Function.Periodic f (p:ℤ)) (ht : p ∣ t) : Function.Periodic f (t:ℤ) := by
  obtain ⟨q,rfl⟩ := ht
  simpa only [Int.natCast_mul,nsmul_eq_mul,mul_comm (q:ℤ)] using h.nsmul q

theorem centered_period_iff {f g : ℤ → ℚ} (a : ℚ) (ha : a ≠ 0)
    (h : ∀ k, f k - f 0 = a*g k) (t : ℤ) :
    Function.Periodic f t ↔ Function.Periodic g t := by
  constructor
  · intro hf k
    apply mul_left_cancel₀ ha
    rw [← h,← h,hf k]
  · intro hg k
    have H₁ := h (k+t)
    have H₂ := h k
    rw [hg k] at H₁
    linarith only [H₁,H₂]

theorem integerFacetFraction_zero_iff (m a k : ℕ) (hm : 0 < m) :
    integerFacetFraction m a (k:ℤ) = 0 ↔ m / m.gcd a ∣ k := by
  rw [residue_den_dvd m a k hm,integerFacetFraction_nat,facetFraction]
  rw [div_eq_zero_iff,or_iff_left (by exact_mod_cast hm.ne')]
  simp only [Nat.cast_eq_zero,Nat.dvd_iff_mod_eq_zero]

theorem sawtooth_least_period (m : ℕ) (hm : 0 < m)
    (c : ℕ → ℚ) (hc : ∀ a ∈ Finset.Ico 1 m, 0 ≤ c a)
    (hAct : ((Finset.Ico 1 m).filter (fun a ↦ 0 < c a)).lcm
      (fun a ↦ m / m.gcd a) = m) :
    LeastPeriod (fun k : ℤ ↦ -∑ a ∈ Finset.Ico 1 m, c a * integerFacetFraction m a k) m := by
  classical
  let f (k : ℤ) := -∑ a ∈ Finset.Ico 1 m, c a * integerFacetFraction m a k
  have hp : Function.Periodic f (m:ℤ) := by
    intro k
    unfold f
    congr 1
    exact sum_congr rfl fun a _ ↦ congrArg (c a * ·) (integerFacetFraction_periodic m a k)
  refine ⟨hm,fun t ht ↦ ⟨?_,periodic_nat_multiple hp⟩⟩
  intro h
  have h0 : f 0 = 0 := by simp [f,integerFacetFraction]
  have hz : f (t:ℤ) = 0 := by
    have he : f ((0:ℤ)+(t:ℤ)) = f 0 := h 0
    rwa [zero_add,h0] at he
  have hs : (∑ a ∈ Finset.Ico 1 m, c a * integerFacetFraction m a (t:ℤ)) = 0 := by
    exact neg_eq_zero.mp hz
  have hnon (a) (ha : a ∈ Finset.Ico 1 m) :
      0 ≤ c a * integerFacetFraction m a (t:ℤ) := by
    apply mul_nonneg (hc a ha)
    unfold integerFacetFraction
    exact div_nonneg (Int.cast_nonneg (Int.emod_nonneg ((a:ℤ)*(t:ℤ)) (Int.natCast_ne_zero.mpr hm.ne')))
      (Nat.cast_nonneg _)
  rw [← hAct,Finset.lcm_dvd_iff]
  intro a ha
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hs a (mem_filter.mp ha).1
  exact (integerFacetFraction_zero_iff m a t hm).mp <|
    (mul_eq_zero.mp hz').resolve_left (mem_filter.mp ha).2.ne'

def divisorIndicator (p : ℕ) (k : ℤ) : ℚ :=
  if (p:ℤ) ∣ k then 0 else -1

theorem divisorIndicator_least_period (p : ℕ) (hp : 0 < p) :
    LeastPeriod (divisorIndicator p) p := by
  have h (t : ℕ) (ht : p ∣ t) : Function.Periodic (divisorIndicator p) (t:ℤ) := by
    have hz : (p:ℤ) ∣ (t:ℤ) := by exact_mod_cast ht
    intro k
    simp only [divisorIndicator,dvd_add_left hz]
  refine ⟨hp,fun t _ ↦ ⟨?_,h t⟩⟩
  intro H
  have H0 : divisorIndicator p (t:ℤ) = 0 := by simpa [divisorIndicator] using H 0
  by_contra ht
  have ht' : ¬ (p:ℤ) ∣ (t:ℤ) := by exact_mod_cast ht
  simp [divisorIndicator,ht'] at H0

/-- At fixed exact indices, each lower least period can be any divisor;
the penultimate and leading least periods are forced. -/
theorem r001_fixed_index_period_spectrum (d : ℕ) (hd : 0 < d) (M p : ℕ → ℕ)
    (hM : ∀ i, 0 < M i) (hTop : M (d+1) = 1)
    (hChain : ∀ j i, j ≤ i → M i ∣ M j) (symm : Bool) :
    (∃ (P : Set (HostAxis (d-1) → ℝ)) (E : ℤ → ℚ[X]),
      IsRationalPolytope P ∧ (interior P).Nonempty ∧
      (symm = true → (fun x : HostAxis (d-1) → ℝ ↦ -x) '' P = P) ∧
      EhrhartPresentation P (M 0) E ∧
      (∀ i ≤ d+1, LeastPeriod (fun k : ℤ ↦ (E k).coeff i) (p i)) ∧
      ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice P i k ↔ M i ∣ k)) ↔
      (∀ i < d, 0 < p i ∧ p i ∣ M i) ∧ p d = M d ∧ p (d+1) = 1 := by
  classical
  have hCard : Fintype.card (HostAxis (d-1)) = d+1 := by
    simp only [HostAxis,Fintype.card_sum,Fintype.card_fin]
    omega
  constructor
  · rintro ⟨P,E,hP,hI,_,hE,hp,hIdx⟩
    obtain ⟨hPer,c,hc,hPha,hAct⟩ :=
      prescribed_fluctuations_necessary d hd hCard P hP hI M hM hChain hIdx E hE
    have H (i : ℕ) (hi : i ≤ d+1) (t : ℤ) :
        Function.Periodic (fun k : ℤ ↦ (E k).coeff i) t ↔
        Function.Periodic (fun k : ℤ ↦ (E k).coeff i - (E 0).coeff i) t :=
      centered_period_iff 1 one_ne_zero (fun k ↦ by rw [one_mul]) t
    have he (i : ℕ) (hi : i ≤ d+1) : p i ∣ M i :=
      ((hp i hi).2 (M i) (hM i)).mp ((H i hi (M i:ℤ)).mpr (hPer i hi))
    refine ⟨fun i hi ↦ ⟨(hp i (by omega)).1,he i (by omega)⟩,?_,?_⟩
    · apply Nat.dvd_antisymm (he d (by omega))
      apply (sawtooth_least_period (M d) (hM d) c hc hAct).2 (p d) (hp d (by omega)).1 |>.mp
      have hh := (H d (by omega) (p d:ℤ)).mp (((hp d (by omega)).2 (p d) (hp d (by omega)).1).mpr dvd_rfl)
      intro k
      exact (hPha (k+(p d:ℤ))).symm.trans ((hh k).trans (hPha k))
    · have h := he (d+1) le_rfl
      rw [hTop] at h
      exact Nat.dvd_one.mp h
  · rintro ⟨hlo,hpd,hpt⟩
    let c (a : ℕ) : ℚ := if a=1 then 1 else 0
    have hc (a : ℕ) (_ : a ∈ Finset.Ico 1 (M d)) : 0 ≤ c a := by
      unfold c
      split_ifs <;> norm_num
    have hAct : ((Finset.Ico 1 (M d)).filter (fun a ↦ 0 < c a)).lcm
        (fun a ↦ M d / (M d).gcd a) = M d := by
      by_cases h : M d = 1
      · simp [h]
      · have h1 : 1 < M d := by have := hM d; omega
        have hset : (Finset.Ico 1 (M d)).filter (fun a ↦ 0 < c a) = {1} := by
          ext a
          by_cases h' : a=1
          · simp [h',c,h1]
          · simp [c,h']
        rw [hset]
        simp
    let g (i : ℕ) (k : ℤ) := if i=d then
      -∑ a ∈ Finset.Ico 1 (M d), c a * integerFacetFraction (M d) a k
      else divisorIndicator (p i) k
    have hG : R001Eligible d M g := by
      refine ⟨?_,c,hc,fun k ↦ by simp [g],hAct⟩
      intro i hi
      have h := hlo i hi
      have H : g i = divisorIndicator (p i) := by funext k; simp [g,hi.ne]
      rw [H]
      exact ⟨((divisorIndicator_least_period _ h.1).2 (M i) (hM i)).mpr h.2,by simp [divisorIndicator]⟩
    obtain ⟨P,E,N,hP,_,hI,hN,hS,hE,hFit,hIdx⟩ :=
      (r001_full_characterization d hd M hM hTop hChain g symm).mpr hG
    have hNQ : (N:ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    obtain ⟨hPer,_,_,_,_⟩ :=
      prescribed_fluctuations_necessary d hd hCard P hP hI M hM hChain hIdx E hE
    refine ⟨P,E,hP,hI,hS,hE,?_,hIdx⟩
    intro i hi
    by_cases h : i=d+1
    · subst i
      rw [hpt]
      have hp := hPer (d+1) le_rfl
      rw [hTop] at hp
      have H : Function.Periodic (fun k : ℤ ↦ (E k).coeff (d+1)) (1:ℤ) :=
        (centered_period_iff 1 one_ne_zero (fun k ↦ by rw [one_mul]) _).mpr hp
      exact ⟨by decide,fun t _ ↦ iff_of_true (periodic_nat_multiple H (one_dvd t)) (one_dvd t)⟩
    · have hid : i ≤ d := by omega
      have hh (t : ℤ) := centered_period_iff (N:ℚ) hNQ (hFit i hid) t
      have hg : LeastPeriod (g i) (p i) := by
        by_cases h' : i=d
        · subst i
          rw [hpd,show g d = (fun k : ℤ ↦ -∑ a ∈ Finset.Ico 1 (M d), c a * integerFacetFraction (M d) a k) from by funext k; simp [g]]
          exact sawtooth_least_period _ (hM d) c hc hAct
        · have hi' : i < d := lt_of_le_of_ne hid h'
          rw [show g i = divisorIndicator (p i) from by funext k; simp [g,h']]
          exact divisorIndicator_least_period _ (hlo i hi').1
      exact ⟨hg.1,fun t ht ↦ (hh t).trans (hg.2 t ht)⟩

/-- The suffix LCM is the minimal possible chain of face indices for
a prescribed admissible period sequence. -/
def suffixPeriodLCM (d : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ :=
  (Finset.Icc i (d+1)).lcm p

theorem suffixPeriodLCM_minimal (d : ℕ) (p M : ℕ → ℕ)
    (hChain : ∀ i j, i ≤ j → M j ∣ M i)
    (hp : ∀ j ≤ d+1, p j ∣ M j) :
    ∀ i, suffixPeriodLCM d p i ∣ M i := by
  intro i
  rw [suffixPeriodLCM,Finset.lcm_dvd_iff]
  intro j hj
  obtain ⟨hij,hjd⟩ := Finset.mem_Icc.mp hj
  exact (hp j hjd).trans (hChain i j hij)

/-- Every positive least-period sequence with leading period one is
realized simultaneously with the componentwise minimal face indices. -/
theorem r001_minimal_indices_for_periods (d : ℕ) (hd : 0 < d) (p : ℕ → ℕ)
    (hp : ∀ i, 0 < p i) (hpTop : p (d+1) = 1) (symm : Bool) :
    let M := suffixPeriodLCM d p
    ∃ (P : Set (HostAxis (d-1) → ℝ)) (E : ℤ → ℚ[X]),
      IsRationalPolytope P ∧ (interior P).Nonempty ∧
      (symm = true → (fun x : HostAxis (d-1) → ℝ ↦ -x) '' P = P) ∧
      EhrhartPresentation P (M 0) E ∧
      (∀ i ≤ d+1, LeastPeriod (fun k : ℤ ↦ (E k).coeff i) (p i)) ∧
      ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice P i k ↔ M i ∣ k) := by
  dsimp only
  let M := suffixPeriodLCM d p
  have hM (i : ℕ) : 0 < M i := by
    refine Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr ?_)
    exact fun j _ ↦ (hp j).ne'
  have hTop : M (d+1) = 1 := by
    simp [M,suffixPeriodLCM,hpTop]
  have hChain (i j : ℕ) (hij : i ≤ j) : M j ∣ M i := by
    apply Finset.lcm_mono
    intro k hk
    exact Finset.mem_Icc.mpr ⟨hij.trans (Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2⟩
  apply (r001_fixed_index_period_spectrum d hd M p hM hTop hChain symm).mpr
  refine ⟨?_,?_,hpTop⟩
  · intro i hi
    exact ⟨hp i,Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)⟩
  · have H : Finset.Icc d (d+1) = {d,d+1} := by
      ext k
      simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
      omega
    simp [M,suffixPeriodLCM,H,hpTop]

#print axioms r001_minimal_indices_for_periods
#print axioms r001_fixed_index_period_spectrum
end
end KiwiLean.R001
