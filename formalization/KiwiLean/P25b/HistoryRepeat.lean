import KiwiLean.P25b.FiniteHistory

/-! R408 §6. A second selection proof using the normalized palette.
Sampling pairs of a record and its next product finds three consecutive
segments with the very same start record, end record and product.
Thus the copied pieces and the two guard edges use existing local
certificates without modifying the branches hanging off the spine. -/
noncomputable section
namespace KiwiLean.P25b.Surgery
open Forward Finset
open scoped Classical
set_option autoImplicit false

variable {M : Type*} [Monoid M] {Q : Finset M} {N : ℕ}

def choices (Q : Finset M) (N : ℕ) : Finset (Stamp Q N × M) :=
  let _ := Fintype.ofFinite (Stamp Q N)
  univ ×ˢ Q

def threshold (Q : Finset M) (N : ℕ) := ((choices Q N).card * 3 + 1) * 3

/-- Here p is already restricted to the displayed occurrences of k. -/
theorem loop (p : Path M) (s : ℕ → Stamp Q N) (k : Fin N)
    (level : ∀ i, i ≤ threshold Q N → (s i).level = k)
    (step : ∀ i j, i < j → j ≤ threshold Q N → Step (s i) (s j) (p.seg i j)) :
    ∃ a b c d e, a+3 ≤ b ∧ b+3 ≤ c ∧ c+3 ≤ d ∧ d < threshold Q N ∧
      s a = s b ∧ s b = s c ∧ s c = s d ∧
      p.seg a b = e ∧ p.seg b c = e ∧ p.seg c d = e ∧ p.seg a d = e ∧
      e*e = e ∧ Step (s a) (s a) e := by
  let _ := Fintype.ofFinite (Stamp Q N)
  let g (i : ℕ) := (s (i*3),p.seg (i*3) (i*3+1))
  have small {i} (hi : i < (choices Q N).card*3+1) : i*3 < threshold Q N :=
    Nat.mul_lt_mul_of_pos_right hi (by omega)
  have hits (i) (hi : i < (choices Q N).card*3+1) : g i ∈ choices Q N :=
    mem_product.mpr ⟨mem_univ _,(step (i*3) (i*3+1) (by omega) (small hi)).mem⟩
  have head {i j} (ij : i < j) (jt : j ≤ threshold Q N) : p.seg i j = p.seg i (i+1) := by
    rcases (show i+1 ≤ j from ij).eq_or_lt with rfl|lt
    · rfl
    have m := level (i+1) (by omega)
    have l := level i (by omega)
    have r := level j jt
    have x := step i (i+1) (by omega) (by omega) k l.ge m.ge
    have y := step (i+1) j lt jt k m.ge r.ge
    rw [← p.add (Nat.le_succ i) lt.le]
    exact x.absorb y l m r
  obtain ⟨a,b,c,d,ab,bc,cd,dh,h₁,h₂,h₃⟩ := four _ _ hits
  have dt := small dh
  have eq : s (a*3) = s (b*3) := congrArg Prod.fst h₁
  have self : Step (s (a*3)) (s (a*3)) (g a).2 := by
    have link := step (a*3) (b*3) (by omega) (by omega)
    rw [← eq,head (by omega : a*3 < b*3) (by omega)] at link
    exact link
  refine ⟨a*3,b*3,c*3,d*3,(g a).2,by omega,by omega,by omega,dt,eq,
    congrArg Prod.fst h₂,congrArg Prod.fst h₃,head (by omega) (by omega),
    (head (by omega) (by omega)).trans (congrArg Prod.snd h₁.symm),
    (head (by omega) (by omega)).trans (congrArg Prod.snd (h₁.trans h₂).symm),
    head (by omega) (by omega),?_,self⟩
  exact (self _ le_rfl le_rfl).idempotent rfl rfl

#print axioms loop
end KiwiLean.P25b.Surgery
