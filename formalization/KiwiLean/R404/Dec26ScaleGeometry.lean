import KiwiLean.R404.Dec26CommonHalfGrid
/-! Honest integer dimensions for each large chart family. Coarse radius
is 2nm, m=t^9; the small relay radius is nt^8; even the microscopic
one-step collar fits into the strict transverse gap. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
noncomputable section

theorem chart_scale_geometry {n t:ℕ}(np:2≤n)(tp:2≤t):
    let m:=t^9; let H:=t^8; let h:=n*H-1; let d:=2*(n*m); let N:=8*m+1
    0<N ∧ 0<n ∧ 4*d<N*n ∧ (∀i:Fin N,i.val*n≤4*d) ∧
    n≤h+1 ∧ n+(h+2)+n*m≤d ∧ n+(h+1)+1<d ∧ h+2<n*m ∧
    2*(4*d)≤16*(n*m) ∧ 24*(n*m)+n+n*H<27*(n*m):=by
  dsimp only
  have n0:0<n:=by omega
  have t0:0<t:=by omega
  have H0:0<t^8:=pow_pos t0 8
  have big:t≤t^8:=by
    calc t≤t*t^7:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left t (Nat.one_le_pow 7 t t0)
         _=t^8:=by ring
  have h2:2≤t^8:=tp.trans big
  have grow:2*t^8≤t^9:=by simpa only [pow_succ t 8,mul_comm (t^8) t] using Nat.mul_le_mul_right (t^8) tp
  have H4:t^8+2≤t^9:=by omega
  have size:n*(t^8+2)≤n*t^9:=Nat.mul_le_mul_left n H4
  have positive:n≤n*t^8:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (Nat.one_le_pow 8 t t0)
  rw [Nat.mul_add] at size
  have shell:n*t^8-1+1=n*t^8:=by omega
  have edge:4*(2*(n*t^9))=8*t^9*n:=by ring
  have length:(8*t^9+1)*n=8*t^9*n+n:=by ring
  refine ⟨by omega,n0,by omega,?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
  intro i
  have l:i.val≤8*t^9:=Nat.le_of_lt_succ i.isLt
  exact edge ▸ Nat.mul_le_mul_right n l

#print axioms chart_scale_geometry
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
