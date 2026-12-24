import KiwiLean.P25b.RepeatHops

/-! R408 §6. Apply the repetition lemma to a displayed path in the
expanded tree. The three consecutive contexts have a common idempotent
transfer, and all expanded hops between the selected endpoints already
occur in the prefix. -/
noncomputable section
namespace KiwiLean.P25b.Surgery
open Forward Finset
open scoped Classical
set_option autoImplicit false

variable {M : Type*} [Monoid M] {p : Path M} {f : ℕ → ℕ} {E H : Finset M}
    {n k : ℕ}

/-- A displayed list of occurrences in one expanded neighbourhood. -/
structure Run (f : ℕ → ℕ) (d : ℕ → ℕ) (k N n : ℕ) : Prop where
  inc : ∀ i j, i < j → j ≤ N → d i < d j
  mark : ∀ i, i ≤ N → f (d i) = k
  low : ∀ t, d 0 ≤ t → t ≤ d N → k ≤ f t
  bound : d N ≤ n

def Blocks (p : Path M) (f : ℕ → ℕ) (d : ℕ → ℕ) (k i : ℕ) (x : M) :=
  ∃ s e, d i ≤ s ∧ s < e ∧ e ≤ d (i+1) ∧ f s = k ∧ f e = k ∧ p.seg s e = x

namespace Run
variable {d : ℕ → ℕ} {N : ℕ} (r : Run f d k N n)
include r

theorem mono {i j : ℕ} (ij : i ≤ j) (jn : j ≤ N) : d i ≤ d j := by
  rcases ij.eq_or_lt with rfl|h
  · exact le_rfl
  exact (r.inc i j h jn).le

theorem first (a : Expanded p f E H n) {i j : ℕ} (ij : i < j) (jn : j ≤ N) :
    p.seg (d i) (d j) = p.seg (d i) (d (i+1)) := by
  have mark (t) (l : t ≤ N) : Neighbours f (d 0) (d N) k (d t) :=
    ⟨r.mono (Nat.zero_le _) l,r.mono l le_rfl,r.mark _ l⟩
  rcases (show i+1 ≤ j from ij).eq_or_lt with eq|lt
  · rw [eq]
  have h := r.inc i (i+1) (by omega) (by omega)
  have g := r.inc (i+1) j lt jn
  rw [← p.add h.le g.le]
  exact a.absorbs _ _ r.bound k _ _ _ _ r.low (mark i (by omega)) (mark _ (by omega))
    (mark _ (by omega)) (mark j jn) h g

theorem values (a : Expanded p f E H n) {i : ℕ} (hi : i < N) {x : M}
    (b : Blocks p f d k i x) : x ∈ H := by
  obtain ⟨s,e,l,se,u,sk,ek,rfl⟩ := b
  have lo := (r.mono (Nat.zero_le _) hi.le).trans l
  have up := u.trans (r.mono hi le_rfl)
  exact a.middle se (up.trans r.bound) (sk.trans ek.symm)
    (fun t st te => sk.le.trans (r.low t (lo.trans st) (te.trans up)))

theorem repeated (a : Expanded p f E H n) (size : N = lengthBound H.card) :
    ∃ i j u v e, i+3 ≤ j ∧ j+3 ≤ u ∧ u+3 ≤ v ∧ v < N ∧ e ∈ H ∧ e*e = e ∧
      p.seg (d i) (d j) = e ∧ p.seg (d j) (d u) = e ∧ p.seg (d u) (d v) = e ∧
      p.seg (d i) (d v) = e ∧
      ∀ t, i ≤ t → t ≤ v → ∀ x, Blocks p f d k t x → ∃ z, z < i ∧ Blocks p f d k z x := by
  let g (t : ℕ) := p.seg (d t) (d (t+1))
  let hops (t : ℕ) := H.filter (Blocks p f d k t)
  have hit (t : ℕ) (lt : t < lengthBound H.card) : g t ∈ hops t := by
    have tn : t < N := by omega
    have h : Blocks p f d k t (g t) :=
      ⟨_,_,le_rfl,r.inc t (t+1) (by omega) tn,le_rfl,r.mark _ tn.le,r.mark _ tn,rfl⟩
    exact mem_filter.mpr ⟨r.values a tn h,h⟩
  obtain ⟨i,j,u,v,ij,ju,uv,vn,eq1,eq2,_,old⟩ :=
    select H hops g (fun _ _ => filter_subset ..) hit
  have same := r.first a (show i < j by omega) (by omega)
  have idemp : g i * g i = g i := by
    have mark (t) (l : t ≤ N) : Neighbours f (d 0) (d N) k (d t) :=
      ⟨r.mono (Nat.zero_le _) l,r.mono l le_rfl,r.mark _ l⟩
    have h := r.inc i (i+1) (by omega) (by omega)
    exact a.absorbs _ _ r.bound k _ _ _ _ r.low (mark i (by omega)) (mark (i+1) (by omega))
      (mark i (by omega)) (mark (i+1) (by omega)) h h
  refine ⟨i,j,u,v,g i,ij,ju,uv,by omega,(mem_filter.mp (hit i (by omega))).1,idemp,
    same,(r.first a (by omega : j < u) (by omega)).trans eq1.symm,
    (r.first a (by omega : u < v) (by omega)).trans (eq1.trans eq2).symm,
    r.first a (by omega : i < v) (by omega),?_⟩
  intro t l h x hx
  obtain ⟨z,zi,hz⟩ := old t l (by omega) x (mem_filter.mpr ⟨r.values a (by omega) hx,hx⟩)
  exact ⟨z,zi,(mem_filter.mp hz).2⟩

#print axioms repeated
end Run
end KiwiLean.P25b.Surgery
