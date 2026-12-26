import KiwiLean.R404.Dec26OrdinaryLegAtoms
import KiwiLean.R404.Dec26ScaleWeightedProgram
/-! EXACT integer re-use of the physical positive observation rectangles,
including walls on the boundary and zero-area/empty clipped intervals.
There is never an assumption that an entire microscopic path dilates. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem meet_scaled (A B:Rect)(n:ℕ):
    meetRects (Frame.scaleRect A n) (Frame.scaleRect B n)=Frame.scaleRect (meetRects A B) n:=by
  simp only [meetRects,Frame.scaleRect,max_mul_of_nonneg _ _ (Int.natCast_nonneg n),
    min_mul_of_nonneg _ _ (Int.natCast_nonneg n)]
theorem box_scaled (c:Site)(r n:ℕ):
    Rect.box (magnify n c) (n*r)=Frame.scaleRect (Rect.box c r) n:=by
  unfold Rect.box Frame.scaleRect magnify
  congr 1 <;> push_cast <;> ring
theorem grow_scaled (P:Rect)(k n:ℕ):
    (Frame.scaleRect P n).grow (n*k)=Frame.scaleRect (P.grow k) n:=by
  unfold Rect.grow Frame.scaleRect
  congr 1 <;> push_cast <;> ring
theorem wall_scaled (c:Site)(r n:ℕ)(s:Side):
    wallSegment (magnify n c) (n*r) s=Frame.scaleRect (wallSegment c r s) n:=by
  obtain ⟨axis,b⟩:=s
  have lo (z:ℤ):z*n-(n:ℤ)*r=(z-r)*n:=by ring
  have hi (z:ℤ):z*n+(n:ℤ)*r=(z+r)*n:=by ring
  cases axis <;> cases b <;> simp [wallSegment,magnify,Frame.scaleRect,lo,hi]
theorem sides_scaled (D:Rect)(n:ℕ)(s:Side):
    boardSide (Frame.scaleRect D n) s=Frame.scaleRect (boardSide D s) n:=by
  obtain ⟨axis,b⟩:=s
  cases axis <;> cases b <;> rfl
theorem side_active_scaled (V D:Rect){n:ℕ}(p:0<n)(s:Side):
    openSide (Frame.scaleRect V n) (Frame.scaleRect D n) s ↔ openSide V D s:=by
  have pos:0<(n:ℤ):=by exact_mod_cast p
  obtain ⟨axis,b⟩:=s
  cases axis <;> cases b <;> exact mul_lt_mul_iff_left₀ pos

theorem center_scaled {N:ℕ}(c:Site)(d r n:ℕ)(s:Gate N):
    center4 (magnify n c) (n*d) (n*r) s=magnify n (center4 c d r s):=by
  obtain ⟨dir,sgn,k⟩:=s
  cases dir <;> cases sgn
  all_goals
    apply Prod.ext
    all_goals
      simp [center4,GPSPlane.Cutoff.Moment.Seam.center,rail,swapXY,magnify]
      ring

theorem bankpiece_scaled {ρ:Type*}{N:ℕ}(cent:ρ→Site)(d r n:ℕ)(i:Port ρ N)(s:Side):
    bankPiece (fun j=>magnify n (cent j)) (n*d) (n*r) i s =
    Frame.scaleRect (bankPiece cent d r i s) n:=by
  unfold bankPiece vertexCenter
  rw [show 2*(n*d)=n*(2*d) by ring,wall_scaled,center_scaled,box_scaled,box_scaled,meet_scaled,meet_scaled]

#print axioms bankpiece_scaled
#print axioms side_active_scaled
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
