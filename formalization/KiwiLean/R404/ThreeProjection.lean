import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three projections of a triangular-lattice crossing

Stop the path at the first visit to each column k. If the ranges of y
and x+y are both close to k throughout, the path makes many excursions.
There are two scales. On a time interval without a large excursion, one
end of each range stays fixed. At a smaller step without an excursion,
the final value must then be close to the moving end of each range.
This cannot happen at two well-separated steps, since (x+y) - y = x
and the difference of two signs cannot equal one.
-/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection

open Finset

private theorem range_pos (t : ℕ) : (range (t+1)).Nonempty :=
  nonempty_range_iff.mpr (by omega)

def low (u : ℕ → ℤ) (t : ℕ) := (range (t+1)).inf' (range_pos t) u
def high (u : ℕ → ℤ) (t : ℕ) := (range (t+1)).sup' (range_pos t) u
def span (u : ℕ → ℤ) (t : ℕ) := high u t - low u t

theorem bounds (u : ℕ → ℤ) {i t : ℕ} (h : i ≤ t) :
    low u t ≤ u i ∧ u i ≤ high u t :=
  ⟨inf'_le u (mem_range_succ_iff.mpr h), le_sup' u (mem_range_succ_iff.mpr h)⟩

theorem low_attained (u : ℕ → ℤ) (t : ℕ) : ∃ i ≤ t, low u t = u i := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' (range_pos t) u
  exact ⟨i,mem_range_succ_iff.mp hi,e⟩

theorem high_attained (u : ℕ → ℤ) (t : ℕ) : ∃ i ≤ t, high u t = u i := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' (range_pos t) u
  exact ⟨i,mem_range_succ_iff.mp hi,e⟩

private theorem nested (u : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) :
    low u b ≤ low u a ∧ high u a ≤ high u b := by
  obtain ⟨i,hi,H⟩ := low_attained u a
  obtain ⟨j,hj,J⟩ := high_attained u a
  rw [H,J]
  exact ⟨(bounds u (hi.trans h)).1,(bounds u (hj.trans h)).2⟩

/-- The left endpoint is excluded so successive excursions use disjoint times. -/
def Calm (u : ℕ → ℤ) (a b : ℕ) (r : ℤ) : Prop :=
  ∀ i j, a < i → i ≤ b → a < j → j ≤ b → u i - u j < r

private theorem fixed_end {u : ℕ → ℤ} {a b : ℕ} {r : ℤ} (ab : a ≤ b)
    (wide : r ≤ span u a) (quiet : Calm u a b r) :
    low u b = low u a ∨ high u b = high u a := by
  have ext := nested u ab
  by_contra! h
  obtain ⟨i,hi,I⟩ := high_attained u b
  obtain ⟨j,hj,J⟩ := low_attained u b
  have ai : a < i := by
    by_contra! le
    have := bounds u le
    omega
  have aj : a < j := by
    by_contra! le
    have := bounds u le
    omega
  have := quiet i j ai hi aj hj
  unfold span at wide
  omega

private theorem follow_high {u : ℕ → ℤ} {a b : ℕ} {r : ℤ}
    (grow : high u a < high u b) (quiet : Calm u a b r) :
    high u b - r < u b ∧ u b ≤ high u b := by
  obtain ⟨i,hi,I⟩ := high_attained u b
  have ai : a < i := by
    by_contra! le
    have := bounds u le
    omega
  have := quiet i b ai hi (by omega) le_rfl
  exact ⟨by omega,(bounds u le_rfl).2⟩

private theorem follow_low {u : ℕ → ℤ} {a b : ℕ} {r : ℤ}
    (grow : low u b < low u a) (quiet : Calm u a b r) :
    low u b ≤ u b ∧ u b < low u b + r := by
  obtain ⟨i,hi,I⟩ := low_attained u b
  have ai : a < i := by
    by_contra! le
    have := bounds u le
    omega
  have := quiet b i (by omega) le_rfl ai hi
  exact ⟨(bounds u le_rfl).1,by omega⟩

private theorem two_stops {u : ℕ → ℤ} {a b c d : ℕ} {r e k l : ℤ}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (fix : low u d = low u a ∨ high u d = high u a)
    (grow₁ : span u a < span u b) (grow₂ : span u c < span u d)
    (s₁ : |span u b - k| ≤ e) (s₂ : |span u d - l| ≤ e)
    (q₁ : Calm u a b r) (q₂ : Calm u c d r) :
    |(u d - u b) - (l - k)| ≤ 2*(e+r) ∨ |(u d - u b) + (l - k)| ≤ 2*(e+r) := by
  have h₁ := nested u ab
  have h₂ := nested u bc
  have h₃ := nested u cd
  simp only [abs_le, span] at grow₁ grow₂ s₁ s₂ ⊢
  rcases fix with h|h
  · have t₁ := follow_high (by omega) q₁
    have t₂ := follow_high (by omega) q₂
    left
    omega
  · have t₁ := follow_low (by omega) q₁
    have t₂ := follow_low (by omega) q₂
    right
    omega

/-- The two other lattice projections sampled along a path. At the
stopping time t k their difference is the column k. -/
structure Sweep (L : ℤ) where
  y : ℕ → ℤ
  z : ℕ → ℤ
  t : ℤ → ℕ
  ordered : ∀ {i j : ℤ}, 0 ≤ i → i ≤ j → j ≤ L → t i ≤ t j
  column : ∀ {i : ℤ}, 0 ≤ i → i ≤ L → z (t i) - y (t i) = i

namespace Sweep

variable {L : ℤ} (s : Sweep L)

def Balanced (e : ℤ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k ≤ L →
    |span s.y (s.t k) - k| ≤ e ∧ |span s.z (s.t k) - k| ≤ e

def Quiet (a b r : ℤ) : Prop :=
  Calm s.y (s.t a) (s.t b) r ∧ Calm s.z (s.t a) (s.t b) r

private theorem slopes {u : ℕ → ℤ} {A B a b c d R r e : ℤ}
    (start : 0 ≤ A) (base : R ≤ A - e) (last : B ≤ L)
    (ha : A ≤ a) (ab : a + 2*e < b) (bc : b ≤ c) (cd : c + 2*e < d)
    (hd : d ≤ B) (ep : 0 < e)
    (bal : ∀ k : ℤ, 0 ≤ k → k ≤ L → |span u (s.t k) - k| ≤ e)
    (q : Calm u (s.t A) (s.t B) R)
    (q₁ : Calm u (s.t a) (s.t b) r) (q₂ : Calm u (s.t c) (s.t d) r) :
    |(u (s.t d) - u (s.t b)) - (d - b)| ≤ 2*(e+r) ∨
      |(u (s.t d) - u (s.t b)) + (d - b)| ≤ 2*(e+r) := by
  have ba := abs_le.mp (bal a (by omega) (by omega))
  have bb := abs_le.mp (bal b (by omega) (by omega))
  have bh := abs_le.mp (bal c (by omega) (by omega))
  have bd := abs_le.mp (bal d (by omega) (by omega))
  have qa : Calm u (s.t a) (s.t d) R := by
    intro i j ai hi aj hj
    have l := s.ordered start ha (by omega)
    have h := s.ordered (by omega) hd last
    exact q i j (l.trans_lt ai) (hi.trans h) (l.trans_lt aj) (hj.trans h)
  have fixed := fixed_end (s.ordered (by omega) (by omega) (by omega)) (by omega) qa
  exact two_stops (s.ordered (by omega) (by omega) (by omega))
    (s.ordered (by omega) bc (by omega)) (s.ordered (by omega) (by omega) (by omega))
    fixed (by omega) (by omega) (abs_le.mpr bb) (abs_le.mpr bd) q₁ q₂

/-- In a quiet larger interval, two well-separated smaller steps
cannot both be quiet at the finer scale. -/
theorem separated {A B a b c d R r e : ℤ}
    (start : 0 ≤ A) (base : R ≤ A - e) (last : B ≤ L)
    (ha : A ≤ a) (ab : a + 2*e < b) (bc : b ≤ c) (cd : c + 2*e < d)
    (hd : d ≤ B) (ep : 0 < e) (gap : 4*(e+r) < d - b)
    (bal : s.Balanced e) (q : s.Quiet A B R)
    (q₁ : s.Quiet a b r) (q₂ : s.Quiet c d r) : False := by
  have y := s.slopes start base last ha ab bc cd hd ep
    (fun k hk kl => (bal k hk kl).1) q.1 q₁.1 q₂.1
  have z := s.slopes start base last ha ab bc cd hd ep
    (fun k hk kl => (bal k hk kl).2) q.2 q₁.2 q₂.2
  have first := s.column (i := b) (by omega) (by omega)
  have second := s.column (i := d) (by omega) (by omega)
  simp only [abs_le] at y z
  omega

/-- k successive, disjoint time intervals in each of which y or x+y
has oscillation at least r. The mesh is uniform in the column index. -/
def Excursions (k : ℕ) (r : ℤ) : Prop :=
  ∃ a d : ℤ, 0 ≤ a ∧ 0 < d ∧ a + k*d ≤ L ∧
    ∀ i : ℕ, i < k → ¬s.Quiet (a + i*d) (a + i*d + d) r

private theorem find_quiet {k : ℕ} {a d r : ℤ} (ha : 0 ≤ a) (hd : 0 < d)
    (endpt : a + k*d ≤ L) (few : ¬s.Excursions k r) :
    ∃ b : ℤ, a ≤ b ∧ b+d ≤ a + k*d ∧ s.Quiet b (b+d) r := by
  by_contra! h
  apply few
  refine ⟨a,d,ha,hd,endpt,?_⟩
  intro i hi
  have lo : 0 ≤ (i : ℤ)*d := mul_nonneg (Int.natCast_nonneg _) hd.le
  have up := mul_le_mul_of_nonneg_right (by omega : (i : ℤ)+1 ≤ k) hd.le
  rw [add_mul,one_mul] at up
  exact h _ (by omega) (by omega)

/-- Take M large blocks, then K finer steps within the first and last
sixteenths of any quiet block. If all three spans agree to tolerance e,
at least one scale has the indicated number of disjoint excursions. -/
theorem many_excursions {M K : ℕ} {R r e : ℤ}
    (ep : 0 < e) (er : e ≤ r) (rR : 16*r ≤ R)
    (fine : (K : ℤ)*(3*e) ≤ r) (coarse : (M : ℤ)*(16*r) ≤ R)
    (room : 3*R ≤ L) (bal : s.Balanced e) :
    s.Excursions M R ∨ s.Excursions K r := by
  by_cases many : s.Excursions M R
  · exact Or.inl many
  right
  by_contra few
  obtain ⟨A,lo,hi,q⟩ := s.find_quiet (a := 2*R) (d := 16*r)
    (by omega) (by omega) (by omega) many
  obtain ⟨a,ha,ab,q₁⟩ := s.find_quiet (a := A) (d := 3*e)
    (by omega) (by omega) (by omega) few
  obtain ⟨c,hc,cd,q₂⟩ := s.find_quiet (a := A + 15*r) (d := 3*e)
    (by omega) (by omega) (by omega) few
  exact s.separated (by omega) (by omega) (by omega) ha (by omega)
    (by omega) (by omega) (by omega) ep (by omega) bal q q₁ q₂

#print axioms many_excursions

end Sweep

end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection
