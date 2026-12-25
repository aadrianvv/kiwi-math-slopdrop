import Mathlib.Data.Nat.Basic

/-! One finite pair of O(n)-gate rows works for every sufficiently fine
microscopic mesh. The panel aspect and all integer roundoffs are paid.
The observation precision n is chosen before the lattice mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor

def panelWidth (n t:ℕ):=t/(4*n)
def panelBuffer (t:ℕ):=t/16

theorem panel_arithmetic {n s t:ℕ}(big:16≤n)(fine:64*n≤t)(thin:16*s≤t):
    let r:=panelWidth n t
    let h:=panelBuffer t
    1≤r ∧ 2*r+2≤h ∧ 2*h+3≤n*r ∧ s+h+3≤n*r ∧ 2*n*r+h+3≤t ∧ n*r≤8*h:=by
  let r:=panelWidth n t
  let h:=panelBuffer t
  have npos:0<n:=by omega
  have rp:16≤r:=(Nat.le_div_iff_mul_le (by omega:0<4*n)).mpr (by omega)
  have dn:r*(4*n)≤t:=Nat.div_mul_le_self .. 
  have nt:t<(r+1)*(4*n):=(Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have s1:16*h≤t:=Nat.mul_div_le .. 
  have s2:t<16*(h+1):=by
    have :=(Nat.div_lt_iff_lt_mul (by decide:0<16)).mp (Nat.lt_succ_self (t/16))
    change t<16*(t/16+1)
    simpa only [Nat.mul_comm] using this
  have a:4*(n*r)≤t:=by simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using dn
  have b:t<4*(n*r)+4*n:=by
    rw [Nat.add_mul,Nat.one_mul] at nt
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using nt
  have rn:16*r≤n*r:=Nat.mul_le_mul_right r big
  change 1≤r ∧ 2*r+2≤h ∧ 2*h+3≤n*r ∧ s+h+3≤n*r ∧ 2*n*r+h+3≤t ∧ n*r≤8*h
  rw [Nat.mul_assoc 2 n r]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

#print axioms panel_arithmetic
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end



