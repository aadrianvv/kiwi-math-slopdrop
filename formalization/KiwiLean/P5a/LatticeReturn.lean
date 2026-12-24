import KiwiLean.P5a.LatticeShift

/-! A bounded list of possible landing times handles periodic laws.
The target is one half-open cell of the actual span; no trajectory
can produce two distinct observed values in that cell. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open MeasureTheory Set Local Filter
noncomputable section

def Returns (π : Measure Proposal) (h R d : ℝ) : Prop :=
  ∃ (T : ℕ) (c : ℝ), 0 < c ∧ ∀ z, |z| ≤ d → ∃ m ≤ T,
    c ≤ land π R m ((Ico 0 h).indicator 1) z

variable {π : Measure Proposal} {B R d a c h : ℝ} {m : ℕ}

theorem cell_test (h : ℝ) : Test ((Ico 0 h).indicator 1) := by
  refine ⟨measurable_const.indicator measurableSet_Ico,fun z ↦ ?_⟩
  by_cases hz : z ∈ Ico 0 h <;> simp [hz]

theorem between {z : ℝ} {n : ℕ} (h₀ : |z| ≤ d) (h₁ : |z+((n:ℝ)+1)*a| ≤ d) :
    |z+a| ≤ d := by
  obtain ⟨h₀,h₀'⟩ := abs_le.mp h₀
  obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁
  rw [abs_le]
  rcases le_total 0 a with ha|ha
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
    constructor <;> linarith
  · have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) ha
    constructor <;> linarith

theorem repeated (hc : 0 < c) (hb : d+B ≤ R/2) (hd : d < R)
    (step : ∀ z, |z|+B ≤ R/2 → ∀ n : ℕ,
      c * land π R n ((Ico 0 h).indicator 1) (z+a) ≤
        land π R (m+n) ((Ico 0 h).indicator 1) z)
    (n : ℕ) (z : ℝ) (hz : |z| ≤ d)
    (he : z+(n:ℝ)*a ∈ Ico 0 h) (hh : h ≤ d) :
    c^n ≤ land π R (n*m) ((Ico 0 h).indicator 1) z := by
  induction n generalizing z with
  | zero =>
    have he' : z ∈ Ico 0 h := by simpa using he
    simp [land,he',hz.trans_lt hd]
  | succ n ih =>
    rw [Nat.cast_succ] at he
    have hu : |z+((n:ℝ)+1)*a| ≤ d := by
      rw [abs_of_nonneg he.1]
      exact he.2.le.trans hh
    have he' : z+a+(n:ℝ)*a ∈ Ico 0 h := by
      rw [show z+a+(n:ℝ)*a = z+((n:ℝ)+1)*a by ring]
      exact he
    rw [pow_succ',Nat.succ_mul,Nat.add_comm (n*m)]
    exact (mul_le_mul_of_nonneg_left (ih (z+a) (between hz hu) he') hc.le).trans
      (step z (by linarith) (n*m))

theorem return_words (hh : 0 < h) (hp : Shift π h) (hn : Shift π (-h)) :
    ∀ᶠ R : ℝ in atTop, Returns π h R (R/5) := by
  obtain ⟨A,u,i,hA,hu,hu',hp⟩ := hp
  obtain ⟨B,v,j,hB,hv,hv',hn⟩ := hn
  filter_upwards [eventually_ge_atTop (5*(h+A+B))] with R hR
  have hd : R/5 < R := by linarith
  have hhd : h ≤ R/5 := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (R/h)
  have hN' := (div_lt_iff₀ hh).mp hN
  let c := min u v
  have hc : 0 < c := lt_min hu hv
  have hc' : c ≤ 1 := (min_le_left u v).trans hu'
  refine ⟨N*(i+j),c^N,by positivity,?_⟩
  intro z hz
  have aux (n m : ℕ) (hm : m ≤ i+j) (hn : (n:ℝ)*h ≤ R) (t : ℝ)
      (ht : c ≤ t) (he : t^n ≤ land π R (n*m) ((Ico 0 h).indicator 1) z) :
      ∃ l ≤ N*(i+j), c^N ≤ land π R l ((Ico 0 h).indicator 1) z := by
    have hl : n ≤ N := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hn.trans_lt hN') hh.le).le
    exact ⟨n*m,Nat.mul_le_mul hl hm,(pow_le_pow_of_le_one hc.le hc' hl).trans
      ((pow_le_pow_left₀ hc.le ht n).trans he)⟩
  obtain ⟨k,he,_⟩ := existsUnique_add_zsmul_mem_Ico hh z 0
  rw [zero_add,zsmul_eq_mul] at he
  rcases le_total 0 k with hk|hk
  · lift k to ℕ using hk
    rw [Int.cast_natCast] at he
    refine aux k i (Nat.le_add_right _ _) ?_ u (min_le_left _ _)
      (repeated hu (by linarith : R/5+A ≤ R/2) hd (hp R _ (cell_test h)) k z hz he hhd)
    linarith [he.2,(abs_le.mp hz).1]
  · let t := (-k).toNat
    have ht : (t:ℝ) = -(k:ℝ) := by
      unfold t
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (neg_nonneg.mpr hk),Int.cast_neg]
    have he' : z+(t:ℝ)*(-h) ∈ Ico 0 h := by rw [ht,neg_mul_neg]; exact he
    refine aux t j (Nat.le_add_left _ _) ?_ v (min_le_right _ _)
      (repeated hv (by linarith : R/5+B ≤ R/2) hd (hn R _ (cell_test h)) t z hz he' hhd)
    linarith [he'.1,(abs_le.mp hz).2]

#print axioms return_words
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
