import KiwiLean.R411.HighScores

/-! # Exact stationary comparison windows above the Chebyshev cap

All comparisons are performed after clearing positive denominators.
The entries of a packet are consecutive Chebyshev derivatives, all
multiplied by the same positive factor. Ordinary windows use comparison
points in thousandths. A final point in millionths denotes a shifted
comparison, retaining the first n Chebyshev extrema.
-/
namespace KiwiLean.R411.HighTable

def packet (n a d : ℕ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1,0,0)
  | m+1 =>
    let k := n-(m+1)
    let w := ((n^2-k^2)*d^2 : ℕ)
    let e := packet n a d m
    (((2*k+1)*d*a:ℕ)*e.1 - ((d:ℤ)^2-(a:ℤ)^2)*e.2.1, w*e.1,w*e.2.1)

def comparison (n k a b d : ℕ) : Prop :=
  let v := packet n a d (n-k)
  let D := (packet n d d (n-k)).1
  let f := v.2.1
  let h := v.2.2
  let z := (h*(v.1*h - f*f)).natAbs
  let amp := (if d=1000 then max (h*h) (h*f*n) else h*h).toNat
  h ≠ 0 ∧ (d=1000 ∨ 0 ≤ h*f) ∧
  b^k*z*10^9 ≤ 10000^k*D.toNat*amp*score n k ∧
  10000^(n-k)*z*10^9 ≤ b^(n-k)*D.toNat*(h*h).toNat*score n k

instance (n k a b d : ℕ) : Decidable (comparison n k a b d) := by
  unfold comparison
  dsimp only
  infer_instance

def verifiedGrid (n k p q : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (q ≤ p ∨ (7*n ≤ 10*k ∧ 82*q ≤ 100*p))
  | (a,b) :: t =>
    if a ≤ 1000 then
      decide (10000 ≤ b ∧ (1000+a)*10*q ≤ b*(q+p) ∧ comparison n k a b 1000) &&
        verifiedGrid n k (b-(1000-a)*10) b t
    else
      decide (a ≤ 1000000 ∧ (1000000-a)*n^2 ≤ 4850000 ∧ 10000 ≤ b ∧
        (1000000+a)*q ≤ 100*b*(q+p) ∧ comparison n k a b 1000000)

def Verified (n : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k+4 ≤ n → 0 < score n k ∧ ∃ t, verifiedGrid n k 0 1 t = true

theorem verify {n : ℕ} (g : List (List (ℕ × ℕ)))
    (h : ∀ i : Fin (n-4), 0 < score n (i.val+1) ∧
      verifiedGrid n (i.val+1) 0 1 (g.getD i.val []) = true) :
    Verified n := by
  intro k hk hr
  have hh := h ⟨k-1,by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hk] at hh
  exact ⟨hh.1,_,hh.2⟩

#print axioms verify
end KiwiLean.R411.HighTable
