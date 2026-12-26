import KiwiLean.R404.Dec26HalfGridLayout
/-! An explicitly bounded board gives all the uniform extent and
inhabitedness needed by the finite chart count. The number of rooms is
controlled by the coarse physical scale only; it does not change order
as the mesoscopic rail width goes to zero. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def coordBound (D:Rect)(B:ℕ):Prop:=-(B:ℤ)≤D.xlo ∧ D.xhi≤B ∧ -(B:ℤ)≤D.ylo ∧ D.yhi≤B
theorem some_coord_bound (D:Rect):∃B:ℕ,0<B ∧ coordBound D B:=by
  refine ⟨D.xlo.natAbs+D.xhi.natAbs+D.ylo.natAbs+D.yhi.natAbs+1,?_,?_⟩
  · omega
  unfold coordBound
  omega

theorem coord_scaled (D:Rect)(B n:ℕ)(ok:coordBound D B):coordBound (Frame.scaleRect D n) (B*n):=by
  obtain ⟨l,r,b,t⟩:=ok
  have p:=Int.natCast_nonneg n
  exact ⟨by simpa only [Frame.scaleRect,Nat.cast_mul,neg_mul] using mul_le_mul_of_nonneg_right l p,
     by simpa only [Frame.scaleRect,Nat.cast_mul] using mul_le_mul_of_nonneg_right r p,
     by simpa only [Frame.scaleRect,Nat.cast_mul,neg_mul] using mul_le_mul_of_nonneg_right b p,
     by simpa only [Frame.scaleRect,Nat.cast_mul] using mul_le_mul_of_nonneg_right t p⟩

theorem dilation_extent (D:Rect){B m K:ℕ}(bounded:coordBound D B)(enough:B+m+1≤K*(2*m))
    {n:ℕ}(np:0<n):∀z∈((Frame.scaleRect D n).grow 1).sites,
      latticeDist (halfShift (n*m)) z≤K*(2*(n*m)):=by
  intro z mem
  have bound:=coord_scaled D B n bounded
  obtain ⟨l,r,b,t⟩:=bound
  change (Frame.scaleRect D n).xlo-(1:ℤ)≤z.1 ∧ z.1≤(Frame.scaleRect D n).xhi+1 ∧
    (Frame.scaleRect D n).ylo-1≤z.2 ∧ z.2≤(Frame.scaleRect D n).yhi+1 at mem
  have scale:(B*n)+(n*m)+1≤K*(2*(n*m)):=by
    have old:=Nat.mul_le_mul_right n enough
    rw [show (B+m+1)*n=B*n+n*m+n by ring,show K*(2*m)*n=K*(2*(n*m)) by ring] at old
    omega
  change max (z.1-((n*m:ℕ):ℤ)).natAbs (z.2-((n*m:ℕ):ℤ)).natAbs≤K*(2*(n*m))
  omega

#print axioms dilation_extent
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
