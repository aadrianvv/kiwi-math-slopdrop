import KiwiLean.P5d.CellBlocks
import KiwiLean.P5a.Lis

/-! Discrete positions start at time zero. Strict means strict in every
coordinate, not just the strict order associated with the product order.
The interpolation transfer only uses the values at observation times. -/
namespace KiwiLean.P5d
open Finset
open scoped Classical
noncomputable section

variable {d n N M : ℕ}

def StrictStep (x y : VectorD d) := ∀ r, x r < y r

def Chain (R : VectorD d → VectorD d → Prop) (x : ℕ → VectorD d) (s : Finset ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → R (x i) (x j)

def chainLength (R : VectorD d → VectorD d → Prop) (n : ℕ) (x : ℕ → VectorD d) :=
  optimum (range n) (Chain R x)

def block (x : ℕ → VectorD d) (M b j : ℕ) := x (M*b+j)

def blockMax (R : VectorD d → VectorD d → Prop) (N M : ℕ) (x : ℕ → VectorD d) :=
  (range N).sup (fun b ↦ chainLength R M (block x M b))

def walk (x : ℕ → VectorD d) (i : ℕ) := ∑ j ∈ range i, x j

def weakLis (n : ℕ) (x : ℕ → VectorD d) := chainLength (· ≤ ·) n (walk x)
def strictLis (n : ℕ) (x : ℕ → VectorD d) := chainLength StrictStep n (walk x)

/-- All observations occur at their mesh times under a common spatial
rescaling. Nothing about the path between these nodes is required. -/
def Samples (n : ℕ) (x : ℕ → VectorD d) (f : WalkPath d) (a : ℝ) :=
  ∀ i < n, ∃ t : ↥unitInterval, (n:ℝ)*(t:ℝ) = i ∧ f t = a • x i

variable {R : VectorD d → VectorD d → Prop} {x : ℕ → VectorD d}
    {s : Finset ℕ} {f : WalkPath d} {a : ℝ}

theorem chain_attained (R : VectorD d → VectorD d → Prop) (n : ℕ) (x : ℕ → VectorD d) :
    ∃ s : Finset ℕ, s ⊆ range n ∧ Chain R x s ∧ s.card = chainLength R n x :=
  optimum_attained _ _ (by simp [Chain])

theorem chain_mono {m : ℕ} (hm : m ≤ n) : chainLength R m x ≤ chainLength R n x := by
  obtain ⟨s,hs,hc,he⟩ := chain_attained R m x
  exact he.symm.trans_le (le_optimum (hs.trans (range_mono hm)) hc)

theorem chain_bound (R : VectorD d → VectorD d → Prop) (n : ℕ) (x : ℕ → VectorD d) :
    chainLength R n x ≤ n := (optimum_le _ _).trans_eq (card_range _)

theorem strict_le_weak (n : ℕ) (x : ℕ → VectorD d) : strictLis n x ≤ weakLis n x := by
  obtain ⟨s,hs,hc,he⟩ := chain_attained StrictStep n (walk x)
  have hw : Chain (· ≤ ·) (walk x) s :=
    fun i hi j hj hij r ↦ (hc i hi j hj hij r).le
  exact he.symm.trans_le (le_optimum hs hw)

/-- Exact overlap with the existing real-increment P5a definition. -/
theorem weakLis_one (n : ℕ) (z : ℕ → ℝ) :
    weakLis n (fun i (_ : Fin 1) ↦ z i) = KiwiLean.P5a.lis n z := by
  let w := fun i (_ : Fin 1) ↦ z i
  have hw (i : ℕ) (r : Fin 1) : walk w i r = KiwiLean.P5a.walk z i := by
    simp [walk,w,KiwiLean.P5a.walk,Finset.sum_apply]
  apply le_antisymm
  · obtain ⟨s,hs,hc,he⟩ := chain_attained (· ≤ ·) n (walk w)
    refine he.symm.trans_le (KiwiLean.P5a.card_le_lis hs ?_)
    intro i hi j hj hij
    rcases hij.eq_or_lt with rfl|hlt
    · exact le_rfl
    · simpa only [hw] using hc i hi j hj hlt 0
  · apply KiwiLean.P5a.lis_le
    intro s hs hm
    have hc : Chain (· ≤ ·) (walk w) s := by
      intro i hi j hj hij r
      rw [hw,hw]
      exact hm hi hj hij.le
    exact le_optimum hs hc

theorem chain_local (hc : Chain R x s) (M b : ℕ) :
    Chain R (block x M b) (locals M s b) := by
  intro i hi j hj hij
  exact hc _ (local_index hi) _ (local_index hj) (Nat.add_lt_add_left hij _)

theorem chain_parents (hM : 0 < M) (ha : 0 ≤ a)
    (hR : ∀ u v, R u v → u ≤ v) (hs : s ⊆ range (N*M)) (hc : Chain R x s)
    (hf : Samples (N*M) x f a) : (parents M s).card ≤ count N f := by
  have hex (i : ℕ) (hi : i ∈ s) := hf i (mem_range.mp (hs hi))
  choose! u hu he using hex
  apply le_optimum (parents_subset hM hs)
  apply parent_hits u
  · intro i hi
    apply cell_parent hM
    unfold cell
    simp only [Set.mem_ofPred_eq,hu i hi]
    exact ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩
  · intro i hi j hj hij
    rw [he i hi,he j hj]
    intro r
    exact mul_le_mul_of_nonneg_left (hR _ _ (hc i hi j hj hij) r) ha

theorem discrete_block_bound (hM : 0 < M) (ha : 0 ≤ a)
    (hR : ∀ u v, R u v → u ≤ v) (hf : Samples (N*M) x f a) :
    chainLength R (N*M) x ≤ count N f * blockMax R N M x := by
  obtain ⟨s,hs,hc,he⟩ := chain_attained R (N*M) x
  rw [← he]
  apply card_le_product (chain_parents hM ha hR hs hc hf)
  intro b hb
  have h₁ : (locals M s b).card ≤ chainLength R M (block x M b) :=
    le_optimum (locals_subset hM s b) (chain_local hc M b)
  exact h₁.trans (Finset.le_sup (f := fun b ↦ chainLength R M (block x M b))
    (parents_subset hM hs hb))

theorem dyadic_walk_bound (k m : ℕ) (ha : 0 ≤ a)
    (hf : Samples (2^(k+m)) (walk x) f a) :
    weakLis (2^(k+m)) x ≤ dyadic k f * blockMax (· ≤ ·) (2^k) (2^m) (walk x) := by
  rw [pow_add] at hf ⊢
  exact discrete_block_bound (by positivity) ha (fun _ _ h ↦ h) hf

#print axioms weakLis_one
#print axioms strict_le_weak
#print axioms discrete_block_bound
#print axioms dyadic_walk_bound
end
end KiwiLean.P5d
