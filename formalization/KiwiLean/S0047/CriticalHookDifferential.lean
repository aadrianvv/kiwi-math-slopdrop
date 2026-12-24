import KiwiLean.S0047.CriticalHookGrowth

/-! Differential branching for the critical hook. From DU = I + UD and
adjunction for a symmetric, nonnegative, biadditive pairing (including the
sign-twisted pairing), creating an isolated skew box raises its diagonal
pairing by at least the number of isolated boxes in the child. Combining
with actual staircase incidence gives the factorial lower bound without
assuming any rank-level inequality or pointwise weight estimate. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section

def raised {V : Type*} (U : V → V) : ℕ → V → V
  | 0,y=>y
  | k+1,y=>U (raised U k y)

theorem derivative_of_raised {V : Type*} [AddCommMonoid V] (U : V →+ V)
    (D : V → V) (relation : ∀x, D (U x)=x+U (D x)) (k : ℕ) (y : V) :
    D (raised U (k+1) y) = (k+1) • raised U k y + raised U (k+1) (D y) := by
  induction k with
  | zero=>simpa [raised] using relation y
  | succ k ih=>
    change D (U (raised U (k+1) y)) = (k+2) • U (raised U k y)+U (raised U (k+1) (D y))
    rw [relation,ih,map_add,map_nsmul]
    change U (raised U k y) + ((k+1) • U (raised U k y) + _) = _
    have Q : (k+2) • U (raised U k y) = (k+1) • U (raised U k y) + U (raised U k y) := succ_nsmul _ _
    rw [Q]
    ac_rfl

theorem differential_local {V : Type*} [AddCommMonoid V] (U : V →+ V) (D : V → V)
    (B : V → V → ℕ) (zeroLeft : ∀z,B 0 z=0)
    (addLeft : ∀x y z,B (x+y) z=B x z+B y z) (symm : ∀x y, B x y=B y x)
    (adjoint : ∀x y, B (U x) y=B x (D y)) (relation : ∀x, D (U x)=x+U (D x))
    (u : ℕ) (y : V) :
    (u+1)*B (raised U u y) (raised U u y)
      ≤ B (U (raised U u y)) (U (raised U u y)) := by
  let X:=raised U u y
  have P (x : V) : B (U x) (U x) = B x x + B (D x) (D x) := by
    calc
      _ = B x (D (U x)) := adjoint _ _
      _ = B x (x+U (D x)) := by rw [relation]
      _ = B (x+U (D x)) x := symm _ _
      _ = _ := by rw [addLeft,adjoint]
  have addn (k : ℕ) (a b : V) : B (k • a) b = k * B a b := by
    induction k with
    | zero=>simp only [zero_smul,zeroLeft,zero_mul]
    | succ k ih=>rw [succ_nsmul,addLeft,ih,Nat.succ_mul]
  have W : u * B X X ≤ B (D X) (D X) := by
    cases u with
    | zero=>simp
    | succ k=>
      change (k+1)*B (U (raised U k y)) (U (raised U k y)) ≤
        B (D (raised U (k+1) y)) (D (raised U (k+1) y))
      rw [adjoint]
      have E := derivative_of_raised U D relation k y
      calc
        _ = B ((k+1) • raised U k y) (D (raised U (k+1) y)) := (addn _ _ _).symm
        _ ≤ B ((k+1) • raised U k y+raised U (k+1) (D y)) (D (raised U (k+1) y)) := by
          rw [addLeft];omega
        _ = _ := by rw [←E]
  change (u+1)*B X X ≤ B (U X) (U X)
  rw [P,Nat.succ_mul]
  omega

theorem isolated_count_link {m r : ℕ} {p : Level m r} {q : Level m (r+1)} (e : Link p q) :
    (isolatedCells m q.val).card=(isolatedCells m p.val).card+1 := by
  classical
  obtain ⟨x,h,eq⟩:=e
  rw [descend_uniq h eq,iso_descend,Finset.card_insert_of_notMem]
  intro hx
  have notin := (Finset.mem_sdiff.mp (mem_isolatedCells.mp hx).1).2
  exact notin (Finset.mem_inter.mp h).2

/-- Instantiating the actual skew characters requires their branching and skew
factorization identities, not the factorial lower bound or the local comparison. -/
theorem hook_floor_from_skew_tower {m : ℕ} (hm : 2 ≤ m)
    {V : Type*} [AddCommMonoid V] (X : YoungDiagram → V) (U : V →+ V) (D : V → V)
    (B : V → V → ℕ) (zeroLeft : ∀z,B 0 z=0) (addLeft : ∀x y z,B (x+y) z=B x z+B y z)
    (symm : ∀x y, B x y=B y x) (adjoint : ∀x y, B (U x) y=B x (D y))
    (relation : ∀x, D (U x)=x+U (D x)) (g : ℕ → ℕ)
    (unit : 1 ≤ ∑p : Level m 0, B (X p.val) (X p.val))
    (at_zero : g 0 ≤ ∑p : Level m 0, B (X p.val) (X p.val))
    (branch : ∀r, r+1 < m → (∑p : Level m (r+1), B (X p.val) (X p.val))=g (r+1)+g r)
    (localErase : ∀r, r+1 < m → ∀p : Level m r, ∀q : Level m (r+1), Link p q → X q.val=U (X p.val))
    (factor : ∀r, r+1 < m → ∀p : Level m r, ∃y, X p.val=raised U (isolatedCells m p.val).card y) :
    m.factorial ≤ 2*g (m-1) := by
  apply hook_floor_from_local hm (fun p=>B (X p) (X p)) g unit at_zero branch
  intro r hr p q h
  obtain ⟨y,E⟩ := factor r hr p
  rw [isolated_count_link h,localErase r hr p q h,E]
  exact differential_local U D B zeroLeft addLeft symm adjoint relation _ _

#print axioms derivative_of_raised
#print axioms differential_local
#print axioms isolated_count_link
#print axioms hook_floor_from_skew_tower
end
end KiwiLean.S0047.CriticalHook
