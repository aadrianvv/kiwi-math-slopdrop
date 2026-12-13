import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators

/-! Counting finite paths that see few large-branching parents,
without any assumption of independence between parent types. -/
namespace KiwiLean.P5e.Branching
open Finset
variable {ι : Type*} [DecidableEq ι]

def masked (next : List ι → Finset ι) (large : List ι → Bool)
    (p : List ι) (n : ℕ) (u : ℕ → Bool) : Finset (List ι) :=
  match n with
  | 0 => {[]}
  | n+1 => if large p = u 0 then
    (next p).biUnion fun i =>
      (masked next large (p ++ [i]) n (fun j => u (j+1))).image (List.cons i)
    else ∅

def cost (u : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if u 0 then 1 else 0) + cost (fun j => u (j+1)) n

variable {next : List ι → Finset ι} {large : List ι → Bool} {C Q : ℕ}

theorem masked_bound (h : ∀ p, (next p).card ≤ C * Q^(if large p then 1 else 0)) :
    ∀ n p u, (masked next large p n u).card ≤ C^n * Q^(cost u n) := by
  intro n
  induction n with
  | zero => intro p u; simp [masked,cost]
  | succ n ih =>
    intro p u
    by_cases hu : large p = u 0
    · simp only [masked,hu,↓reduceIte,cost]
      refine card_biUnion_le.trans ((sum_le_sum
        (fun i _ => card_image_le.trans (ih (p ++ [i]) (fun j => u (j+1))))).trans ?_)
      rw [sum_const,Nat.nsmul_eq_mul]
      refine (Nat.mul_le_mul_right _ (h p)).trans_eq ?_
      rw [hu,pow_succ,pow_add]
      ac_rfl
    · simp [masked,hu]

def shortMask (n : ℕ) (u : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then u ⟨i,h⟩ else false

def boundedPaths (next : List ι → Finset ι) (large : List ι → Bool)
    (p : List ι) (n k : ℕ) : Finset (List ι) := by
  classical
  exact ((univ : Finset (Fin n → Bool)).filter (fun u => cost (shortMask n u) n ≤ k)).biUnion
    (fun u => masked next large p n (shortMask n u))

theorem boundedPaths_bound (hQ : 1 ≤ Q)
    (h : ∀ p, (next p).card ≤ C * Q^(if large p then 1 else 0))
    (p : List ι) (n k : ℕ) :
    (boundedPaths next large p n k).card ≤ 2^n * (C^n * Q^k) := by
  classical
  unfold boundedPaths
  refine card_biUnion_le.trans ((sum_le_sum
    (fun u hu => (masked_bound h n p (shortMask n u)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (mem_filter.mp hu).2)))).trans ?_)
  rw [sum_const,Nat.nsmul_eq_mul]
  refine Nat.mul_le_mul_right _ (card_filter_le _ _ |>.trans_eq ?_)
  simp [Fintype.card_pi]

def follows (next : List ι → Finset ι) (p : List ι) : List ι → Prop
  | [] => True
  | i::s => i ∈ next p ∧ follows next (p ++ [i]) s

def nodeMask (large : List ι → Bool) (p : List ι) : (s : List ι) → ℕ → Bool
  | [], _ => false
  | _::_, 0 => large p
  | i::s, j+1 => nodeMask large (p ++ [i]) s j

theorem mask_congr (p : List ι) (n : ℕ) {u v : ℕ → Bool}
    (huv : ∀ i < n, u i = v i) :
    masked next large p n u = masked next large p n v ∧ cost u n = cost v n := by
  induction n generalizing p u v with
  | zero => simp [masked,cost]
  | succ n ih =>
    have h₀ := huv 0 (Nat.succ_pos n)
    have h₁ (i : ℕ) (hi : i < n) := huv (i+1) (by omega)
    simp only [masked,cost,h₀]
    constructor
    · have h₂ : (fun i => (masked next large (p ++ [i]) n (fun j => u (j+1))).image (List.cons i)) =
          (fun i => (masked next large (p ++ [i]) n (fun j => v (j+1))).image (List.cons i)) := by
        funext i
        rw [(ih (p ++ [i]) h₁).1]
      rw [h₂]
    · rw [(ih p h₁).2]

theorem follows_mem_masked (p s : List ι) (h : follows next p s) :
    s ∈ masked next large p s.length (nodeMask large p s) := by
  induction s generalizing p with
  | nil => simp [masked]
  | cons i s ih =>
    change i ∈ next p ∧ follows next (p ++ [i]) s at h
    simp only [List.length_cons,masked,nodeMask,↓reduceIte]
    exact mem_biUnion.mpr ⟨i,h.1,mem_image.mpr ⟨s,ih (p ++ [i]) h.2,rfl⟩⟩

theorem follows_mem_bounded (p s : List ι) (k : ℕ)
    (h : follows next p s) (hk : cost (nodeMask large p s) s.length ≤ k) :
    s ∈ boundedPaths next large p s.length k := by
  classical
  let u : Fin s.length → Bool := fun i => nodeMask large p s i
  have he (i : ℕ) (hi : i < s.length) : shortMask s.length u i = nodeMask large p s i := by
    simp [shortMask,hi,u]
  obtain ⟨hm,hc⟩ := mask_congr (next := next) (large := large) p s.length he
  exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hc.trans_le hk⟩,
    hm ▸ follows_mem_masked (large := large) p s h⟩

/-- At scale R = r² with r ≥ 32, the paths of depth n with at most
floor(n/5) large ancestors have cardinality at most R^(9n/10).
The fifth-power formulation keeps the entire count in natural numbers. -/
theorem subcritical {r : ℕ} (hr : 32 ≤ r)
    (h : ∀ p, (next p).card ≤ if large p then r^4 else r)
    (p : List ι) (n : ℕ) :
    (boundedPaths next large p n (n/5)).card^5 ≤ r^(9*n) := by
  have hh (p : List ι) : (next p).card ≤ r * (r^3)^(if large p then 1 else 0) := by
    have H := h p
    by_cases hz : large p = true
    · simpa only [hz,↓reduceIte,pow_one,← pow_succ'] using H
    · simpa [hz] using H
  have hcard := boundedPaths_bound (C := r) (Q := r^3) (by exact Nat.one_le_pow _ _ (by omega)) hh p n (n/5)
  refine (Nat.pow_le_pow_left hcard 5).trans ?_
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  have h₂ : (2:ℕ)^(n*5) ≤ r^n := by
    rw [Nat.mul_comm n 5,pow_mul]
    exact Nat.pow_le_pow_left (by simpa using hr) n
  calc
    _ ≤ r^n * (r^(n*5) * r^(3*(n/5*5))) := Nat.mul_le_mul_right _ h₂
    _ = r^(n + (n*5 + 3*(n/5*5))) := by simp only [pow_add]
    _ ≤ r^(9*n) := Nat.pow_le_pow_right (by omega) (by omega)

def largeDepths (large : List ι → Bool) (p s : List ι) : Finset ℕ :=
  (range s.length).filter (fun j => nodeMask large p s j)

private theorem mask_count (u : ℕ → Bool) (n : ℕ) :
    ((range n).filter (fun j => u j)).card = cost u n := by
  induction n generalizing u with
  | zero => simp [cost]
  | succ n ih =>
    simp only [cost,card_filter,sum_range_succ']
    rw [← card_filter,ih]
    ac_rfl

theorem many_regular_large (p s : List ι) (D : Finset ℕ)
    (h : follows next p s) (hD : 10 * D.card ≤ s.length)
    (hs : s ∉ boundedPaths next large p s.length (s.length/5)) :
    s.length ≤ 10 * ((largeDepths large p s) \ D).card := by
  have hh : s.length/5 < cost (nodeMask large p s) s.length := by
    exact lt_of_not_ge (fun hn => hs (follows_mem_bounded p s _ h hn))
  have hc : (largeDepths large p s).card = cost (nodeMask large p s) s.length :=
    mask_count _ _
  have ht := card_le_card_sdiff_add_card (s := largeDepths large p s) (t := D)
  omega

#print axioms boundedPaths_bound
#print axioms many_regular_large
#print axioms subcritical
#print axioms follows_mem_bounded
end KiwiLean.P5e.Branching
