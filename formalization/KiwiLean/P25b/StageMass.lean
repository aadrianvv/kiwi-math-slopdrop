import KiwiLean.P25b.Picture

/-! R408 §6. A natural-valued alternative to the component multiset.
For a tree with fewer than B tips, charge each binary node B^m,
where m counts tips below the root of its rigid component. All charges
strictly below a branching component together cost less than a single
branch of that component. Unary suppression uses the number of nodes
as a secondary measure. -/
namespace KiwiLean.P25b.Surgery.Picture
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {Q : Finset (Products P)} {N : ℕ}

def tips : Picture Q N → ℕ
  | tip .. => 1
  | pass _ _ t | gate _ _ t => t.tips
  | fork _ _ l r => l.tips + r.tips

def size : Picture Q N → ℕ
  | tip .. => 1
  | pass _ _ t | gate _ _ t => t.size + 1
  | fork _ _ l r => l.size + r.size + 1

/-- Branches before the first elastic edges. -/
def branches : Picture Q N → ℕ
  | tip .. | gate .. => 0
  | pass _ _ t => t.branches
  | fork _ _ l r => l.branches + r.branches + 1

def mass (B : ℕ) : Picture Q N → ℕ → ℕ
  | tip .., _ => 0
  | pass _ _ t, m => mass B t m
  | gate _ _ t, _ => mass B t t.tips
  | fork _ _ l r, m => mass B l m + mass B r m + B^m

theorem positive (t : Picture Q N) : 0 < t.tips := by
  induction t <;> simp only [tips] <;> omega

theorem lower (B m : ℕ) (t : Picture Q N) :
    t.branches * B^m ≤ mass B t m := by
  induction t generalizing m with
  | tip | gate => simp [branches]
  | pass _ _ _ ih => exact ih m
  | fork _ _ _ _ l r =>
    simp only [branches,mass,Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.add_le_add (l m) (r m)) _

theorem total {B m : ℕ} (bp : 0 < B) (t : Picture Q N) (tm : t.tips ≤ m) :
    mass B t m ≤ (t.tips-1)*B^m := by
  induction t generalizing m with
  | tip => simp [mass]
  | pass _ _ _ ih => exact ih tm
  | gate _ _ t ih =>
    exact (ih le_rfl).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp tm))
  | fork _ _ l r a b =>
    rw [tips] at tm ⊢
    have := positive l
    have := positive r
    rw [mass,show l.tips+r.tips-1=(l.tips-1)+(r.tips-1)+1 by omega,
      Nat.add_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.add_le_add (a (by omega)) (b (by omega))) _

theorem refined {B m : ℕ} (bp : 0 < B) (t : Picture Q N) (tm : t.tips ≤ m)
    (room : t.tips < m ∨ 0 < t.branches) :
    mass B t m ≤ t.branches * B^m + (t.tips-1)*B^(m-1) := by
  induction t with
  | tip => simp [mass]
  | pass _ _ _ ih => exact ih tm room
  | gate _ _ t =>
    simp only [branches,tips] at room
    have lt : t.tips ≤ m-1 := by omega
    refine le_add_left (le_trans (total bp t le_rfl) ?_)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp lt)
  | fork _ _ l r a b =>
    rw [tips] at tm ⊢
    have := positive l
    have := positive r
    have al := a (by omega) (.inl (by omega))
    have br := b (by omega) (.inl (by omega))
    rw [mass,branches,show l.tips+r.tips-1=(l.tips-1)+(r.tips-1)+1 by omega]
    simp only [Nat.add_mul,one_mul]
    omega

/-- A strictly smaller upper component suffices, whatever happens
to the lower components during pruning and duplication. -/
theorem cheaper {B m : ℕ} {t u : Picture Q N} (tm : t.tips ≤ m) (tb : t.tips < B)
    (drop : t.branches < u.branches) (still : 0 < t.branches) :
    mass B t m < mass B u m := by
  have bp : 0 < B := by omega
  have mp : 0 < m := (positive t).trans_le tm
  have little : (t.tips-1)*B^(m-1) < B^m := by
    conv => rhs; rw [← Nat.sub_add_cancel mp,pow_succ,mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos bp _)
  apply lt_of_le_of_lt (refined bp t tm (.inr still))
  apply lt_of_lt_of_le _ (lower B m u)
  have := Nat.mul_le_mul_right (B^m) drop
  rw [Nat.succ_mul] at this
  omega

#print axioms cheaper
end KiwiLean.P25b.Surgery.Picture
