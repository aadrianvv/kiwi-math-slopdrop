import KiwiLean.R552.InsertionTail
import KiwiLean.R552.CompletionCounts

/-!
# Discarded patterns in the fixed-block transfer

All loss is charged to subsets of a specified wrong-edge set. A subset
may be infeasible, and admissible completions need only be bounded by
the full rectangular completion count.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Polynomial
open scoped Nat Topology
namespace KiwiLean.R552.Sparse

variable {ι : Type*}

def omitted (L : Finset ι) (h : ℕ) (g : Finset ι → ℕ) : ℕ :=
  ∑ J ∈ L.powerset with h < J.card, g J

theorem omitted_bound {L : Finset ι} {h d M : ℕ} {g : Finset ι → ℕ}
    (hg : ∀ J ⊆ L, h < J.card → (g J : ℝ) ≤ (Real.exp 1 / d)^J.card * M) :
    (omitted L h g : ℝ) ≤ tail L.card d h * M := by
  let T := L.powerset.filter fun J => h < J.card
  have hm : ∀ J ∈ T, J.card ∈ Ico (h+1) (L.card+1) := by
    intro J hJ
    exact mem_Ico.mpr ⟨(mem_filter.mp hJ).2,
      Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp hJ).1))⟩
  rw [omitted, Nat.cast_sum, ← sum_fiberwise_of_maps_to hm, tail, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hs : T.filter (fun J => J.card = j) ⊆ L.powersetCard j := by
    intro J hJ
    exact mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp (mem_filter.mp hJ).1).1,
      (mem_filter.mp hJ).2⟩
  have hcard := card_le_card hs
  rw [card_powersetCard] at hcard
  rw [mul_assoc]
  refine le_trans (sum_le_card_nsmul _ _ ((Real.exp 1 / d)^j * M) ?_) ?_
  · intro J hJ
    obtain ⟨h0,h1⟩ := mem_filter.mp hJ
    obtain ⟨h2,h3⟩ := mem_filter.mp h0
    rw [← h1]
    exact hg J (mem_powerset.mp h2) h3
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

def Dominated (q d k : ℕ) (L : Finset ι) (h : ℕ) (g : Finset ι → ℕ) : Prop :=
  ∀ J ⊆ L, h < J.card → g J = 0 ∨
    ∃ a b : Fin q → ℕ, (∀ i, a i ≤ d) ∧ (∀ i, b i ≤ d) ∧
      (∑ i, (a i + b i) = 2*J.card) ∧ J.card ≤ k ∧
      g J ≤ completions d a b (k - J.card)

theorem Dominated.bound {q d k h : ℕ} {L : Finset ι} {g : Finset ι → ℕ}
    (hd : 0 < d) (hg : Dominated q d k L h g) :
    (omitted L h g : ℝ) ≤ tail L.card d h * ((blockPolynomial d ^ q).coeff k : ℝ) := by
  apply omitted_bound
  intro J hJ hh
  rcases hg J hJ hh with hz | ⟨a,b,ha,hb,hs,hk,hle⟩
  · rw [hz,Nat.cast_zero]; positivity
  have hi := fixed_insertions hd ha hb hs (k - J.card)
  rw [Nat.sub_add_cancel hk,matchingCount_blockGraph] at hi
  exact le_trans (by exact_mod_cast hle) hi

/-- Sufficient purely finite coverage data for the fixed-block transfer.
The error estimate itself follows from the sparse insertion bound. -/
theorem counts_of_sparse {q s : ℕ} {α β : Type*} [Fintype α]
    {d : ℕ → ℕ} {P : ℕ → ℕ[X]} {C : Profile.Completions q s d α β}
    (hd : Tendsto d atTop atTop)
    (hl : ∀ᶠ n in atTop, ∀ b ≤ q*d n, C.retainedCount n b ≤ (P n).coeff (q*d n-b))
    {I : ℕ → Type*} (L : ∀ n, Finset (I n))
    (hR : Tendsto (fun n => ((L n).card : ℝ) / (d n : ℝ)^2) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, ∃ g : Finset (I n) → ℕ,
      Dominated q (d n) (q*d n-s) (L n) (cutoff (L n).card (d n)) g ∧
      (P n).coeff (q*d n-s) ≤ C.retainedCount n s +
        omitted (L n) (cutoff (L n).card (d n)) g) :
    C.Counts P := by
  refine ⟨hl,fun n => tail (L n).card (d n) (cutoff (L n).card (d n)),
    tail_negligible hd hR,?_⟩
  filter_upwards [hd.eventually (eventually_gt_atTop 0),hc] with n hn h
  obtain ⟨g,hg,hc'⟩ := h
  exact le_trans (by exact_mod_cast hc') (add_le_add_right (hg.bound hn) _)

#print axioms counts_of_sparse
end KiwiLean.R552.Sparse
