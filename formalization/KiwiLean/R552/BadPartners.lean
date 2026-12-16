import KiwiLean.R552.BadExchange

/-!
# The expected number of bad vertices with a bad partner

The charge on a bad vertex covers its partner, its free neighbors,
and all high-free-degree neighbors. It only uses the one-set vacancy
bound and the total expected free count on the bad set itself.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K L x : ℝ} {M : State V} {d : ℕ}

def charge (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) (a : V) (M : State V) : ℝ :=
  1 + vacancyCount (G.neighborFinset a) M +
    (∑ b ∈ G.neighborFinset a, (freeDegree G M b:ℝ)) / K

lemma charge_nonneg (hk : 0 ≤ K) (a : V) (M : State V) : 0 ≤ charge G K a M := by
  unfold charge
  exact add_nonneg (add_nonneg zero_le_one (vacancy_nonneg _ _))
    (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hk)

lemma degree_charge (hr : G.IsRegularOfDegree d) (hk : 0 < K)
    (hM : IsMatching G M) (a : V) :
    (d:ℝ) ≤ ((usable G K M a).card:ℝ) + charge G K a M := by
  let S := G.neighborFinset a
  let P (b : V) := b ∉ free M ∧ s(a,b) ∉ M ∧ (freeDegree G M b:ℝ) ≤ K
  let _ : DecidablePred P := fun b => by unfold P; infer_instance
  have hh (b : V) : (1:ℝ) ≤ (if P b then 1 else 0) +
      ((if b = mate M a then 1 else 0) + freeTest {b} M + (freeDegree G M b:ℝ) / K) := by
    have hu : 0 ≤ (freeDegree G M b:ℝ) / K := by positivity
    rw [freeTest_singleton]
    by_cases h : (freeDegree G M b:ℝ) ≤ K
    · by_cases hf : b ∈ free M
      · simp only [hf,ite_true]
        split_ifs <;> linarith
      · by_cases he : s(a,b) ∈ M
        · have hb := (mate_of_edge hM he).symm
          rw [ite_eq_left hb]
          split_ifs <;> linarith
        · rw [ite_eq_left (show P b from ⟨hf,he,h⟩)]
          split_ifs <;> linarith
    · have h' : 1 ≤ (freeDegree G M b:ℝ) / K := by rw [le_div_iff₀ hk,one_mul]; exact le_of_not_ge h
      split_ifs <;> linarith
  have he := sum_le_sum (s := S) fun b _ => hh b
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,div_eq_mul_inv,← sum_mul,
    sum_ite_eq',sum_boole] at he
  have hz : (S.card:ℝ) = d := by rw [show S = G.neighborFinset a by rfl,
    G.card_neighborFinset_eq_degree,hr.degree_eq]
  rw [hz] at he
  change (d:ℝ) ≤ ((S.filter P).card:ℝ) + (1 + (∑ b ∈ S, freeTest {b} M) +
    (∑ b ∈ S, (freeDegree G M b:ℝ)) / K)
  rw [div_eq_mul_inv]
  split_ifs at he <;> linarith

lemma total_charge (hr : G.IsRegularOfDegree d) (hk : 0 < K)
    (B : Finset V) (hM : IsMatching G M) :
    (d:ℝ) * (bothBad B M).card ≤ ((forward G B K M).card:ℝ) + ∑ a ∈ B, charge G K a M := by
  have hh := sum_le_sum (s := bothBad B M) fun a _ => degree_charge hr hk hM a
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib] at hh
  rw [forward,card_pairs_real]
  exact hh.trans (add_le_add_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => charge_nonneg hk.le a M) _)

lemma mean_charge (hr : G.IsRegularOfDegree d) (hx : 0 ≤ x) (hk : 0 < K)
    (hy : ∀ a, vacancyMean G x (G.neighborFinset a) ≤ L) (a : V) :
    gibbsMean G x (charge G K a) ≤ 1 + L + d * L / K := by
  have hs : (∑ b ∈ G.neighborFinset a, vacancyMean G x (G.neighborFinset b)) ≤ (d:ℝ) * L := by
    simpa only [G.card_neighborFinset_eq_degree,hr.degree_eq] using
      sum_le_size (T := G.neighborFinset a) fun b _ => hy b
  unfold charge
  simp_rw [degree_eq_vacancy]
  rw [mean_add,mean_add,mean_const G hx,mean_div,mean_sum]
  exact add_le_add (add_le_add_right (hy a) _) (div_le_div_of_nonneg_right hs hk.le)

theorem expected_bad_partners (hr : G.IsRegularOfDegree d)
    (hx : 0 ≤ x) (hk : 0 < K) (hy : ∀ a, vacancyMean G x (G.neighborFinset a) ≤ L)
    (B : Finset V) :
    (d:ℝ) * gibbsMean G x (fun M => ((bothBad B M).card:ℝ)) ≤
      x * (((B.card:ℝ) * (K+2)) * vacancyMean G x B) +
        B.card * (1 + L + d * L / K) := by
  have he := mean_le G hx (fun _ hM => total_charge hr hk B hM)
  rw [mean_mul,mean_add,mean_sum] at he
  exact he.trans (add_le_add (bad_exchange B hx hk.le)
    (sum_le_size fun a _ => mean_charge hr hx hk hy a))

#print axioms expected_bad_partners
end KiwiLean.R552.High
