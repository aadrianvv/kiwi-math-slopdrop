module

public import KiwiLean.AuditA3

@[expose] public section

namespace KiwiLean.AuditA3

theorem audit_a3_ranked_closure {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (k : ℕ) :
    maxRoots p d (k+d) = p^(d-1) * maxRoots p d k ↔
      padicValNat p (d-1).factorial ≤ k := by
  exact sharp_onset hp hd k

#print axioms audit_a3_ranked_closure

end KiwiLean.AuditA3
