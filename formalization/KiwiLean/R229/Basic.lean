import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# R229: type-two pure `O`-sequences — the rank numbers of a box

A pure monomial order ideal of type two has two maximal monomials `A` and `B` of a common degree `e`,
and its rank numbers are the numbers of divisors of degree `k` of `A` or `B`, i.e. the rank numbers
of the union `box A ∪ box B` of the two exponent boxes.  This file sets up that combinatorial model:
the box, its total degree, the rank numbers `rank V k`, and the two exact facts used by the proof of
unimodality, namely vanishing above the total degree and the complement symmetry
`rank V k = rank V (deg V - k)`.

The remaining obligations of the ranked statement — the truncated-drop recursion, its
log-concavity and support, the nested-box comparisons, and the assembly proving that
`fun k => rank A k + rank B k - rank (A ⊓ B) k` is unimodal when `deg A = deg B` — are not yet
formalized; see `formalization/R229-SCOPE.md`.
-/

namespace KiwiLean.R229
open Finset

variable {r : ℕ}

/-- The box of exponent vectors below `V`. -/
def box (V : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (V i + 1))

theorem mem_box {V v : Fin r → ℕ} : v ∈ box V ↔ ∀ i, v i ≤ V i := by
  simp [box, Fintype.mem_piFinset]

theorem card_box (V : Fin r → ℕ) : (box V).card = ∏ i, (V i + 1) := by
  simp [box]

/-- The total degree of an exponent vector. -/
def deg (V : Fin r → ℕ) : ℕ := ∑ i, V i

/-- The rank numbers of the monomial order ideal of the box. -/
def rank (V : Fin r → ℕ) (k : ℕ) : ℕ := ((box V).filter (fun v => ∑ i, v i = k)).card

theorem rank_eq_zero_of_lt {V : Fin r → ℕ} {k : ℕ} (h : deg V < k) : rank V k = 0 := by
  rw [rank, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv hk
  have h1 : ∑ i, v i ≤ deg V := by
    rw [deg]
    exact Finset.sum_le_sum (fun i _ => (mem_box.mp hv) i)
  omega

/-- The complementary exponent vector inside the box. -/
def compl (V v : Fin r → ℕ) : Fin r → ℕ := fun i => V i - v i

theorem compl_mem (V v : Fin r → ℕ) : compl V v ∈ box V := by
  rw [mem_box]
  intro i
  exact Nat.sub_le _ _

theorem sum_compl {V v : Fin r → ℕ} (hv : ∀ i, v i ≤ V i) :
    ∑ i, compl V v i = deg V - ∑ i, v i := by
  show ∑ i, (V i - v i) = deg V - ∑ i, v i
  have h1 : ∑ i, (V i - v i) + ∑ i, v i = deg V := by
    rw [← Finset.sum_add_distrib, deg]
    exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hv i))
  omega

theorem compl_involutive {V v : Fin r → ℕ} (hv : ∀ i, v i ≤ V i) :
    compl V (compl V v) = v := by
  funext i
  rw [compl, compl, Nat.sub_sub_self (hv i)]

/-- **Complement symmetry.** The rank numbers of a box are symmetric about half the total degree. -/
theorem rank_compl {V : Fin r → ℕ} {k : ℕ} (hk : k ≤ deg V) :
    rank V k = rank V (deg V - k) := by
  classical
  unfold rank
  refine Finset.card_bij (fun v _ => compl V v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨compl_mem V v, ?_⟩
    rw [sum_compl (mem_box.mp hv.1), hv.2]
  · intro v hv w hw h
    rw [Finset.mem_filter] at hv hw
    have hv' := mem_box.mp hv.1
    have hw' := mem_box.mp hw.1
    have := congrFun h
    funext i
    have h4 : V i - v i = V i - w i := congrFun h i
    calc v i = V i - (V i - v i) := (Nat.sub_sub_self (hv' i)).symm
      _ = V i - (V i - w i) := by rw [h4]
      _ = w i := Nat.sub_sub_self (hw' i)
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hw' := mem_box.mp hw.1
    refine ⟨compl V w, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨compl_mem V w, ?_⟩
      rw [sum_compl hw', hw.2]
      omega
    · exact compl_involutive hw'

end KiwiLean.R229

#print axioms KiwiLean.R229.card_box
#print axioms KiwiLean.R229.rank_eq_zero_of_lt
#print axioms KiwiLean.R229.sum_compl
#print axioms KiwiLean.R229.rank_compl
