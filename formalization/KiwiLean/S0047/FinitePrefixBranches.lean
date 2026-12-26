import KiwiLean.S0047.FinitePrefixTree

/-! A coverage tree can be checked in smaller theorems below a common prefix. -/
namespace KiwiLean.S0047.FiniteCore.Prefix
noncomputable section

theorem verify_fork {b : Book} {k cap n : ℕ} {v : List ℕ} {ps : List Plan}
    (pos : 0 < n)
    (pass : branches (fun j => verify b k (v++[j]) j (n-j)) (min cap n) ps = true) :
    verify b (k+1) v cap n (.fork ps) = true := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨pos,pass⟩

theorem branches_step {f : ℕ → Plan → Bool} {k : ℕ} {p : Plan} {ps : List Plan}
    (head : f (k+1) p = true) (tail : branches f k ps = true) :
    branches f (k+1) (p::ps) = true := by
  rw [branches,Bool.and_eq_true]
  exact ⟨head,tail⟩

theorem branches_done {f : ℕ → Plan → Bool} : branches f 0 [] = true := rfl

#print axioms verify_fork
#print axioms branches_step
end
end KiwiLean.S0047.FiniteCore.Prefix
