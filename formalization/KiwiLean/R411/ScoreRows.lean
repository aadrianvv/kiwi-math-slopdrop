import KiwiLean.R411.ScoreSound

/-! Each row lists upper square-root brackets in ten-thousandths.
Zero selects the first endpoint test. Positive entries use the
fractional test at z = 1/10 or z = 3/2. -/
namespace KiwiLean.R411.HighTable
set_option autoImplicit false

def check (n k d p q : ℕ) : Bool :=
  if d = 0 then first n k
  else if 95 ≤ n ∧ n < 2*k then
    second n k (3/2) ((d:Fr)/10000) ((q:Fr)/10000) (12247/10000)
  else second n k (1/10) ((d:Fr)/10000) ((p:Fr)/10000) (3162/10000)

def Done (n : ℕ) := ∀ k, 1 ≤ k → k+4 ≤ n → Reached n k

theorem done_of {n : ℕ} (hn : 17 ≤ n) (p q : ℕ) (g : List ℕ)
    (h : ∀ i : Fin (n-4), check n (i.val+1) (g.getD i.val 0) p q = true) : Done n := by
  intro k hk hr
  have hh := h ⟨k-1,by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hk,check] at hh
  split_ifs at hh
  · exact first_ok hk (by omega) hh
  · exact second_ok hn hk (by omega) hh
  exact second_ok hn hk (by omega) hh

#print axioms done_of
end KiwiLean.R411.HighTable
