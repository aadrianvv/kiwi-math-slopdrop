import KiwiLean.P25b.ForwardPool

/-! R408 §4. A single-pass form of the rank decomposition. At each
threshold r we remember a path product of rank at least r. Whenever
one would fall below r we reset it and every higher record. On an
interval with no reset up to r, products of rank r are recovered from
the endpoint records and an image. If the rank is higher there is
at most one reset at r+1. -/
noncomputable section
namespace KiwiLean.P25b.Normalize
open Forward Finset
open scoped Classical
set_option autoImplicit false

variable {M : Type*} [Monoid M]

structure Scale (M : Type*) [Monoid M] where
  good : M → Prop
  rank : M → ℕ
  height : ℕ
  top : rank 1 = height
  bound : ∀ x, good x → rank x ≤ height
  left : ∀ x y, good (x*y) → good x → rank (x*y) ≤ rank x
  right : ∀ x y, good (x*y) → good y → rank (x*y) ≤ rank y
  fiber : M → M → Finset M
  recover : ∀ x y, good y → rank (x*y) = rank y → y ∈ fiber x (x*y)

namespace Scale
variable (R : Scale M)

def keep (x : ℕ → M) (y : M) (r : ℕ) :=
  ∀ i, i ≤ r → i ≤ R.rank (x i * y)

/-- Every update depends only on the current stack and the new edge. -/
def step (x : ℕ → M) (y : M) (r : ℕ) : M :=
  if R.keep x y r then x r * y else 1

def trace (p : Path M) : ℕ → ℕ → M
  | 0 => fun _ => 1
  | t+1 => R.step (trace p t) (p.seg t (t+1))

theorem floor (p : Path M) (t r : ℕ) (rh : r ≤ R.height) :
    r ≤ R.rank (R.trace p t r) := by
  cases t with
  | zero => exact rh.trans_eq R.top.symm
  | succ t =>
    rw [trace,step]
    split
    · exact ‹R.keep _ _ r› r le_rfl
    exact rh.trans_eq R.top.symm

def stable (p : Path M) (r s e : ℕ) : Prop :=
  ∀ t, s ≤ t → t < e → R.keep (R.trace p t) (p.seg t (t+1)) r

structure Valid (p : Path M) (n : ℕ) : Prop where
  unit : ∀ i, i ≤ n → p.seg i i = 1
  good : ∀ i j, i ≤ j → j ≤ n → R.good (p.seg i j)

variable {R} {p : Path M} {n : ℕ}

theorem between (v : R.Valid p n) {r s e : ℕ} (se : s ≤ e) (en : e ≤ n)
    (st : R.stable p r s e) : R.trace p s r * p.seg s e = R.trace p e r := by
  induction e,se using Nat.le_induction with
  | base => rw [v.unit s en,mul_one]
  | succ t lt ih =>
    rw [← p.add lt (Nat.le_succ t),← mul_assoc,ih (by omega)
      (fun i l u => st i l (by omega)),trace,step,ite_eq_left (st t lt (Nat.lt_succ_self _))]

theorem no_more (v : R.Valid p n) {r s e b : ℕ} (sb : s ≤ b) (be : b ≤ e) (en : e ≤ n)
    (st : R.stable p r s e) (high : r < R.rank (p.seg s e)) (reset : R.trace p b (r+1) = 1) :
    R.stable p (r+1) b e := by
  induction e,be using Nat.le_induction with
  | base => intro t bt tb; omega
  | succ t bt ih =>
    have prev : r < R.rank (p.seg s t) := by
      rw [← p.add (sb.trans bt) (Nat.le_succ t)] at high
      refine high.trans_le (R.left _ _ ?_ (v.good _ _ (by omega) (by omega)))
      rw [p.add (sb.trans bt) (Nat.le_succ t)]
      exact v.good _ _ (by omega) en
    have old := ih (by omega) (fun i l u => st i l (by omega)) prev
    intro i bi it k kr
    rcases (show i ≤ t by omega).eq_or_lt with rfl|lt
    · rcases kr.eq_or_lt with rfl|lt
      · have eq := between v bt (by omega) old
        rw [reset,one_mul] at eq
        rw [← eq,p.add bt (Nat.le_succ _)]
        rw [← p.add sb (Nat.le_succ_of_le bt)] at high
        refine high.trans_le (R.right _ _ ?_ (v.good _ _ (by omega) en))
        rw [p.add sb (Nat.le_succ_of_le bt)]
        exact v.good _ _ (by omega) en
      exact st _ (sb.trans bt) (Nat.lt_succ_self _) k (by omega)
    exact old i bi lt k kr

theorem divide (v : R.Valid p n) {r s e : ℕ} (en : e ≤ n)
    (st : R.stable p r s e) (high : r < R.rank (p.seg s e)) :
    R.stable p (r+1) s e ∨ ∃ b, s ≤ b ∧ b < e ∧
        R.stable p (r+1) s b ∧ R.stable p (r+1) (b+1) e := by
  by_cases ok : R.stable p (r+1) s e
  · exact .inl ok
  unfold stable at ok
  push Not at ok
  let bad (t : ℕ) := s ≤ t ∧ t < e ∧ ¬R.keep (R.trace p t) (p.seg t (t+1)) (r+1)
  have ex : ∃ t, bad t := ok
  obtain ⟨sb,be,fail⟩ := Nat.find_spec ex
  exact .inr ⟨Nat.find ex,sb,be,
    fun t l u => by_contra fun h => Nat.find_min ex u ⟨l,u.trans be,h⟩,
    no_more v (by omega) be en st high (by rw [trace,step,ite_eq_right fail])⟩


/-- A fixed palette of edge and record values suffices to bound the
products of all paths, independently of their lengths. -/
def diagonal (R : Scale M) (A : Finset M) : Finset M :=
  A.biUnion fun x => A.biUnion (R.fiber x)

def palette (D E : Finset M) : ℕ → Finset M
  | 0 => D
  | d+1 =>
    let P := palette D E d
    D ∪ (P ∪ image₂ (· * ·) (image₂ (· * ·) P E) P)

theorem record_good (v : R.Valid p n) {t : ℕ} (tn : t ≤ n) (r : ℕ) :
    R.good (R.trace p t r) := by
  suffices ∃ i, i ≤ t ∧ R.trace p t r = p.seg i t by
    obtain ⟨i,it,eq⟩ := this
    rw [eq]
    exact v.good i t it tn
  induction t with
  | zero => exact ⟨0,le_rfl,(v.unit 0 tn).symm⟩
  | succ t ih =>
    rw [trace,step]
    split
    · obtain ⟨i,it,eq⟩ := ih (by omega)
      exact ⟨i,by omega,by rw [eq,p.add it (Nat.le_succ t)]⟩
    exact ⟨t+1,le_rfl,(v.unit _ tn).symm⟩

theorem products_aux (v : R.Valid p n) {A E : Finset M}
    (rec_mem : ∀ t, t ≤ n → ∀ r, r ≤ R.height → R.trace p t r ∈ A)
    (edge : ∀ t, t < n → p.seg t (t+1) ∈ E)
    (d r s e : ℕ) (rh : r+d = R.height)
    (se : s ≤ e) (en : e ≤ n) (st : R.stable p r s e) :
    p.seg s e ∈ palette (R.diagonal A) E d := by
  have low {r s e : ℕ} (rh : r ≤ R.height) (se : s ≤ e) (en : e ≤ n)
      (st : R.stable p r s e) (le : R.rank (p.seg s e) ≤ r) :
      p.seg s e ∈ R.diagonal A := by
    have good := v.good s e se en
    have eq := between v se en st
    have same : R.rank (R.trace p s r * p.seg s e) = R.rank (p.seg s e) := by
      apply le_antisymm (R.right _ _ (by rw [eq]; exact record_good v en r) good)
      · rw [eq]
        exact le.trans (R.floor p e r rh)
    exact mem_biUnion.mpr ⟨_,rec_mem s (se.trans en) r rh,
      mem_biUnion.mpr ⟨_,rec_mem e en r rh,by
        rw [← eq]; exact R.recover _ _ good same⟩⟩
  induction d generalizing r s e with
  | zero => exact low (by omega) se en st ((R.bound _ (v.good _ _ se en)).trans (by omega))
  | succ d ih =>
    rw [palette]
    rcases le_or_gt (R.rank (p.seg s e)) r with le|gt
    · exact mem_union_left _ (low (by omega) se en st le)
    refine mem_union_right _ ?_
    rcases divide v en st gt with all|⟨b,sb,be,l,u⟩
    · exact mem_union_left _ (ih _ _ _ (by omega) se en all)
    have hl := ih (r+1) s b (by omega) sb (by omega) l
    have hr := ih (r+1) (b+1) e (by omega) be en u
    rw [← p.add (show s ≤ b+1 by omega) be,← p.add sb (Nat.le_succ b)]
    exact mem_union_right _ (mem_image₂_of_mem
      (mem_image₂_of_mem hl (edge b (by omega))) hr)

theorem products (v : R.Valid p n) {A E : Finset M}
    (rec_mem : ∀ t, t ≤ n → ∀ r, r ≤ R.height → R.trace p t r ∈ A)
    (edge : ∀ t, t < n → p.seg t (t+1) ∈ E)
    {s e : ℕ} (se : s ≤ e) (en : e ≤ n) :
    p.seg s e ∈ palette (R.diagonal A) E R.height := by
  refine products_aux v rec_mem edge R.height 0 s e (by omega) se en ?_
  intro _ _ _ i le
  exact le.trans (Nat.zero_le _)

#print axioms products
end Scale
end KiwiLean.P25b.Normalize
