import KiwiLean.S0005.CutLayer

/-! S0005. Success on a consecutive range of concentric scales
has the exact probability given by independence of disjoint windows. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

abbrev central := Icc (1/4:ℝ) (3/8)

namespace Plan
variable (P : Plan)
variable {s t : ℝ} {k n : ℕ}

def R (n : ℕ) := 1/(8*(P.B:ℝ)^n)

@[simp] theorem R_zero : P.R 0 = 1/8 := by simp [R]

theorem Bpos : 0 < (P.B:ℝ) := by linarith [P.big]

theorem R_pos (n : ℕ) : 0 < P.R n := by
  have := P.Bpos
  unfold R
  positivity

theorem R_succ (n : ℕ) : (P.B:ℝ)*P.R (n+1) = P.R n := by
  have := P.Bpos
  unfold R
  rw [pow_succ]
  field_simp

theorem R_small (n : ℕ) : 100*P.R (n+1) ≤ P.R n := by
  exact (mul_le_mul_of_nonneg_right P.big (P.R_pos _).le).trans_eq (P.R_succ n)

theorem R_lt (n : ℕ) : P.R (n+1) < P.R n := by linarith [P.R_small n,P.R_pos (n+1)]

theorem R_anti : StrictAnti P.R := strictAnti_nat_of_succ_lt P.R_lt

theorem R_le (n : ℕ) : P.R n ≤ 1/8 := by
  simpa only [R_zero] using P.R_anti.antitone (Nat.zero_le n)

theorem before (ht : t ∈ central) (n : ℕ) : 0 ≤ t-P.R n := by linarith [ht.1,P.R_le n]

theorem after (ht : t ∈ central) (n : ℕ) : t+P.R n ≤ 1 := by linarith [ht.2,P.R_le n]

def pile (W : ℝ → Ω → ℂ) (t : ℝ) (k n : ℕ) :=
  {ω | ∀ i : ℕ, k ≤ i → i < n → ω ∈ P.layer W t (P.R (i+1)) (P.R i)}

theorem pile_mono (W : ℝ → Ω → ℂ) (t : ℝ) {k' n' : ℕ} (a : k ≤ k') (b : n' ≤ n) :
    P.pile W t k n ⊆ P.pile W t k' n' :=
  fun _ h i hi hj => h i (a.trans hi) (hj.trans_le b)

theorem pile_win (W : ℝ → Ω → ℂ) (t : ℝ) (k n : ℕ) :
    MeasurableSet[outside W t (P.R n) (P.R k)] (P.pile W t k n) := by
  simp only [pile,ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    MeasurableSet.iInter fun hj => ?_
  exact outside_mono W t (P.R_anti.antitone (show i+1 ≤ n from hj)) (P.R_anti.antitone hi)
    _ (P.layer_meas W t (P.R_lt i).le)

theorem pile_inner (W : ℝ → Ω → ℂ) (t : ℝ) (k n : ℕ) :
    MeasurableSet[window W (t-P.R k) (t+P.R k)] (P.pile W t k n) :=
  outside_inner W t (P.R_pos n).le (P.R_pos k).le _ (P.pile_win W t k n)

theorem pile_succ (W : ℝ → Ω → ℂ) (t : ℝ) (h : k ≤ n) :
    P.pile W t k (n+1) = P.pile W t k n ∩ P.layer W t (P.R (n+1)) (P.R n) := by
  ext ω
  exact ⟨fun f => ⟨P.pile_mono W t le_rfl (Nat.le_succ n) f,f n h (by omega)⟩,
    fun f i hi hj => by
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|h'
      · exact f.2
      · exact f.1 i hi h'⟩

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem pile_meas (h : Brownian μ W) (t : ℝ) (k n : ℕ) : MeasurableSet (P.pile W t k n) :=
  win_le h _ _ _ (P.pile_inner W t k n)

theorem pile_mass (h : Brownian μ W) (ht : t ∈ central) (k n : ℕ) :
    μ.real (P.pile W t k n) = P.q μ W ^ (n-k) := by
  induction n with
  | zero =>
    have e : P.pile W t k 0 = univ := by ext; simp [pile]
    simp [e]
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have hL := P.R_lt n
      have hR := P.R_pos (n+1)
      have m := P.layer_meas W t hL.le
      have eq : μ.real (P.pile W t k n ∩ P.layer W t (P.R (n+1)) (P.R n)) =
          μ.real (P.pile W t k n) * μ.real (P.layer W t (P.R (n+1)) (P.R n)) := by
        rcases hkn.eq_or_lt with rfl|hkn'
        · have e : P.pile W t k k = univ := by ext; simp [pile]; omega
          simp [e]
        have hl := P.R_anti hkn'
        have hv := P.R_pos n
        have J := win_sides h (P.before ht k) (show t-P.R k ≤ t-P.R n by linarith)
          (show t-P.R n < t+P.R n by linarith)
          (show t+P.R n < t+P.R k by linarith) (P.after ht k)
        exact real_indep J (P.pile_win W t k n) (outside_inner W t hR.le hv.le _ m)
      rw [P.pile_succ W t hkn,eq,ih,P.layer_mass h hR.le hL (P.before ht n) (P.after ht n),
        show n+1-k=n-k+1 by omega,pow_succ]
    · have e : P.pile W t k (n+1) = univ := by ext; simp [pile]; omega
      simp [e,show n+1-k=0 by omega]

theorem q_le (h : Brownian μ W) : P.q μ W ≤ 1 := by
  have ht : (1/4:ℝ) ∈ central := by constructor <;> norm_num
  have l := P.pile_mass h ht 0 1
  simpa only [l,Nat.sub_zero,pow_one,probReal_univ] using (measureReal_mono (μ:=μ) (subset_univ (P.pile W (1/4) 0 1)))

end Plan
#print axioms Plan.pile_mass
end KiwiLean.S0005.Cut
