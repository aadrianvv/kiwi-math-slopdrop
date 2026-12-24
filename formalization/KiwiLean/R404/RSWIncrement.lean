import KiwiLean.R404.NarrowAspectRSW
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum

/-! # Removing the bounded boards from the finite RSW problem

A single open row forces a crossing, and a single closed column prevents one.
This gives moduli uniform in the bias on every bounded set of board sizes.
In particular the large-board argument need never glue a degenerate overlap.
The two line probabilities suffice, without any independence assumption about
crossing events. The walk in `board` uses the definition of `Triangular.Walk`
with adjacency as a parameter, so one may specialize it to `RectangleBlock.core`.
-/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Aspect

open Relation Set

abbrev Vertex := ℤ × ℤ
abbrev Colouring := Vertex → Bool

/-- All sites strictly between the two end sides, in the first inner row. -/
def row (w : ℕ) : Set Colouring :=
  {ω | ∀ i : ℤ, 0 < i → i < (w : ℤ) → ω (i,1) = true}

/-- Closing the first inner column blocks every horizontal crossing. -/
def column (h : ℕ) : Set Colouring :=
  {ω | ∀ i : ℤ, 0 < i → i < (h : ℤ) → ω (1,i) = false}

def inside (ω : Colouring) (w h : ℕ) : Set Vertex :=
  {z | ω z = true ∧ 0 < z.1 ∧ z.1 < 0 + (w : ℤ) ∧ 0 < z.2 ∧ z.2 < 0 + (h : ℤ)}

def board (adj : Vertex → Vertex → Prop) (w h : ℕ) : Set Colouring :=
  {ω | ∃ a b : Vertex, a.1 = 0 + 1 ∧ b.1 = 0 + (w : ℤ) - 1 ∧
    a ∈ inside ω w h ∧ ReflTransGen (fun u v => adj u v ∧ v ∈ inside ω w h) a b}

theorem board_excludes_column (adj : Vertex → Vertex → Prop) (w h : ℕ) :
    Disjoint (board adj w h) (column h) := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨a,_,ha,_,⟨col,_,_,lo,hi⟩,_⟩ closed
  have hc := closed a.2 lo (by omega)
  have he : (1,a.2) = a := Prod.ext (by change (1 : ℤ) = a.1; omega) rfl
  rw [he,col] at hc
  contradiction

theorem row_forces_board {adj : Vertex → Vertex → Prop}
    (east : ∀ i : ℤ, adj (i,1) (i+1,1)) {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h) :
    row w ⊆ board adj w h := by
  intro ω op
  have mem (i : ℤ) (lo : 0 < i) (hi : i < (w : ℤ)) : (i,1) ∈ inside ω w h :=
    ⟨op i lo hi,lo,by change i < 0 + (w : ℤ); omega,by norm_num,by change (1 : ℤ) < 0 + h; omega⟩
  let R := fun u v => adj u v ∧ v ∈ inside ω w h
  have line (j : ℕ) (hj : j+2 ≤ w) : ReflTransGen R (1,1) (1+(j : ℤ),1) := by
    induction j with
    | zero => simp; exact .refl
    | succ j ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (ih (by omega)).tail ⟨east _,mem _ (by omega) (by omega)⟩
  exact ⟨(1,1),(1+((w-2 : ℕ) : ℤ),1),by norm_num,by dsimp; omega,
    mem 1 (by decide) (by omega),line _ (by omega)⟩

variable {B K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- These sandwich bounds are only needed on the small boards. -/
structure Lines (C : B → ℕ → ℕ → K) (bias : B → K) : Prop where
  range : ∀ p, 0 ≤ bias p ∧ bias p ≤ 1
  low : ∀ p w h, 2 ≤ w → 2 ≤ h → bias p ^ (w-1) ≤ C p w h
  high : ∀ p n, 2 ≤ n → C p n n + (1-bias p) ^ (n-1) ≤ 1

omit [IsStrictOrderedRing K] in
theorem lines_of_product {adj : Vertex → Vertex → Prop}
    (east : ∀ i : ℤ, adj (i,1) (i+1,1))
    (P : B → Set Colouring → K) (bias : B → K)
    (range : ∀ p, 0 ≤ bias p ∧ bias p ≤ 1)
    (mono : ∀ p A D, A ⊆ D → P p A ≤ P p D)
    (excl : ∀ p n, Disjoint (board adj n n) (column n) →
      P p (board adj n n) + P p (column n) ≤ 1)
    (massRow : ∀ p w, 2 ≤ w → P p (row w) = bias p ^ (w-1))
    (massCol : ∀ p n, 2 ≤ n → P p (column n) = (1-bias p) ^ (n-1)) :
    Lines (fun p w h => P p (board adj w h)) bias := by
  refine ⟨range,?_,?_⟩
  · intro p w h hw hh
    exact (massRow p w hw).symm.le.trans (mono p _ _ (row_forces_board east hw hh))
  · intro p n hn
    rw [← massCol p n hn]
    exact excl p n (board_excludes_column ..)

variable {C : B → ℕ → ℕ → K} {bias : B → K}

private theorem bernoulli_step {a : K} (hu : a ≤ 1) (j : ℕ) :
    1 - (j : K)*a ≤ (1-a)^j := by
  have b := one_add_mul_le_pow (show (-2 : K) ≤ -a by linarith) j
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at b
  exact b

/-- A bounded height and width give an explicit positive modulus. -/
theorem finite_positive (L : Lines C bias) {N : ℕ} (hN : 0 < N)
    {δ : K} (hd : 0 < δ) (p : B) {n w : ℕ}
    (hn : 2 ≤ n) (hw : n ≤ w) (cap : w ≤ N) (sq : δ ≤ C p n n) :
    (δ / (N : K))^N ≤ C p w n := by
  have cp : (0 : K) < N := Nat.cast_pos.mpr hN
  obtain ⟨hp,up⟩ := L.range p
  have bound : δ / (N : K) ≤ bias p := by
    rw [div_le_iff₀ cp,mul_comm]
    have h := (pow_le_pow_of_le_one (sub_nonneg.mpr up) (sub_le_self 1 hp)
      (show n-1 ≤ N by omega))
    linarith only [sq,h,L.high p n hn,bernoulli_step up N]
  exact ((pow_le_pow_left₀ (div_pos hd cp).le bound N).trans
    (pow_le_pow_of_le_one hp up (by omega : w-1 ≤ N))).trans (L.low p w n (by omega) hn)

/-- The closed column forces the bias to be close to one. -/
theorem finite_at_one (L : Lines C bias) {N : ℕ} (hN : 0 < N)
    {t : K} (ht : 0 < t) (p : B) {n w : ℕ} (hn : 2 ≤ n) (hw : n ≤ w) (cap : w ≤ N)
    (sq : 1 - t^N/2 ≤ C p n n) : 1 - (N : K)*t ≤ C p w n := by
  obtain ⟨hp,up⟩ := L.range p
  have near : 1 - bias p ≤ t := by
    by_contra! h
    have low := (pow_le_pow_left₀ ht.le h.le N).trans
      (pow_le_pow_of_le_one (sub_nonneg.mpr up) (sub_le_self 1 hp) (by omega : n-1 ≤ N))
    linarith only [low,L.high p n hn,sq,pow_pos ht N]
  have est := bernoulli_step (sub_le_self 1 hp) N
  rw [sub_sub_cancel] at est
  exact ((sub_le_sub_left (mul_le_mul_of_nonneg_left near
    (Nat.cast_pos.mpr hN).le) 1).trans est).trans
      ((pow_le_pow_of_le_one hp up (by omega : w-1 ≤ N)).trans (L.low p w n (by omega) hn))

/-- Only glue boards with a positive inner side length. -/
structure InnerGluing (C : B → ℕ → ℕ → K) : Prop where
  cut : ∀ p n w v, 3 ≤ n → n ≤ w → w ≤ v → C p v n ≤ C p w n
  join : ∀ p n w v, 3 ≤ n → n ≤ w → n ≤ v →
    C p w n * (C p v n * C p n n) ≤ C p (w + (v - n)) n

/-- The extension is rounded down in inner coordinates. This is the size
one gets by taking an integral subrectangle on the coloured board. -/
def increment (n : ℕ) := n + (n-2)/15

private theorem large_bound (G : InnerGluing C) (p : B) {n k : ℕ}
    (hn : 17 ≤ n) (hk : 2 ≤ k) {q : K} (hq : 0 ≤ q)
    (seed : q ≤ C p (increment n) n) :
    q^(cost (3*k+1)) ≤ C p (k*n) n := by
  let D := fun (b : B) (w h : ℕ) => if 3 ≤ h then C b w h else 0
  have g : Gluing D := by
    constructor
    · intro b h w v _ hw hv
      by_cases hh : 3 ≤ h
      · simpa only [D,ite_eq_left hh] using G.cut b h w v hh hw hv
      · simp [D,hh]
    · intro b h w v _ hw hv
      by_cases hh : 3 ≤ h
      · simpa only [D,ite_eq_left hh] using G.join b h w v hh hw hv
      · simp [D,hh]
  let d := (n-2)/15
  have h3 : 3 ≤ n := by omega
  have cover : n ≤ 45*d := by dsimp [d]; omega
  have s : q ≤ D p (n+d) n := by simpa only [D,ite_eq_left h3,increment,d] using seed
  have span : k*n ≤ n + (15*(3*k+1-1)-1+1)*d := by
    rw [show 15*(3*k+1-1)-1+1 = k*45 by omega,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left k cover).trans (Nat.le_add_left _ _)
  have hh := (chain g p (d := d) (by omega : 2 ≤ n) hq s (15*(3*k+1-1)-1)).trans
    (g.cut p n (k*n) _ (by omega) (by
      exact (Nat.one_mul n).symm.le.trans (Nat.mul_le_mul_right _ (by omega))) span)
  simpa only [D,ite_eq_left h3,cost] using hh

/-- The cutoff may depend on the input probability. -/
theorem positive_of_tail (L : Lines C bias) (G : InnerGluing C)
    (seed : ∀ δ : K, 0 < δ → δ < 1 → ∃ q : K, 0 < q ∧ ∃ N : ℕ,
      ∀ p n, N ≤ n → 17 ≤ n → δ ≤ C p n n → q ≤ C p (increment n) n) :
    ∀ k : ℕ, 2 ≤ k → ∀ δ : K, 0 < δ → δ < 1 → ∃ q : K, 0 < q ∧
      ∀ p n, 2 ≤ n → δ ≤ C p n n → q ≤ C p (k*n) n := by
  intro k hk δ hd hu
  obtain ⟨q,hq,N,step⟩ := seed δ hd hu
  let M := k*(N+17)
  have mp : 0 < M := Nat.mul_pos (by omega) (by omega)
  refine ⟨min ((δ / (M : K))^M) (q^(cost (3*k+1))),
    lt_min (pow_pos (div_pos hd (Nat.cast_pos.mpr mp)) _) (pow_pos hq _),?_⟩
  intro p n hn sq
  by_cases big : N+17 ≤ n
  · exact (min_le_right _ _).trans
      (large_bound G p (by omega) hk hq.le (step p n (by omega) (by omega) sq))
  · have nw : n ≤ k*n := (Nat.one_mul n).symm.le.trans (Nat.mul_le_mul_right _ (by omega))
    exact (min_le_left _ _).trans (finite_positive L mp hd p hn nw
      (Nat.mul_le_mul_left _ (by omega)) sq)

/-- A large-board estimate at one likewise suffices for all heights and all biases. -/
theorem at_one_of_tail (L : Lines C bias) (G : InnerGluing C)
    (seed : ∀ δ : K, 0 < δ → ∃ e : K, 0 < e ∧ e < 1/2 ∧ ∃ N : ℕ,
      ∀ p n, N ≤ n → 17 ≤ n → 1-e ≤ C p n n → 1-δ ≤ C p (increment n) n) :
    ∀ k : ℕ, 2 ≤ k → ∀ δ : K, 0 < δ → ∃ e : K, 0 < e ∧ e < 1/2 ∧
      ∀ p n, 2 ≤ n → 1-e ≤ C p n n → 1-δ ≤ C p (k*n) n := by
  intro k hk δ hd
  let j := cost (3*k+1)
  have jp : (0 : K) < j := Nat.cast_pos.mpr (by unfold j cost; omega)
  let t := min (δ / (j : K)) 1
  have tp : 0 < t := lt_min (div_pos hd jp) zero_lt_one
  have tu : t ≤ 1 := min_le_right _ _
  have small : (j : K) * t ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ jp).mp (min_le_left _ _)
  obtain ⟨e,he,eh,N,step⟩ := seed t tp
  let M := k*(N+17)
  have mp : 0 < M := Nat.mul_pos (by omega) (by omega)
  have cm : (0 : K) < M := Nat.cast_pos.mpr mp
  let u := δ / (M : K)
  have up : 0 < u := div_pos hd cm
  refine ⟨min e (u^M/2),lt_min he (div_pos (pow_pos up _) zero_lt_two),
    lt_of_le_of_lt (min_le_left _ _) eh,?_⟩
  intro p n hn sq
  by_cases big : N+17 ≤ n
  · have s := step p n (by omega) (by omega)
      ((sub_le_sub_left (min_le_left _ _) 1).trans sq)
    exact ((sub_le_sub_left small 1).trans (bernoulli_step tu j)).trans
      (large_bound G p (by omega) hk (sub_nonneg.mpr tu) s)
  · have nw : n ≤ k*n := (Nat.one_mul n).symm.le.trans (Nat.mul_le_mul_right _ (by omega))
    have me : (M : K)*u = δ := mul_div_cancel₀ _ cm.ne'
    have h := finite_at_one L mp up p hn nw (Nat.mul_le_mul_left _ (by omega))
      ((sub_le_sub_left (min_le_right _ _) 1).trans sq)
    rwa [me] at h

#print axioms lines_of_product
#print axioms finite_positive
#print axioms finite_at_one
#print axioms positive_of_tail
#print axioms at_one_of_tail
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Aspect
