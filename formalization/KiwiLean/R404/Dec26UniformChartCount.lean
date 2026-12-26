import KiwiLean.R404.Dec26HalfGridLayout
/-! An explicit uniform bound on the number of MACROSCOPIC rooms,
independent of the fine gate width and of both protected tips. One
extra outer row gives a concrete inhabited index, even if the core
terminals themselves lie on opposite sides of the physical board. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def maxRooms (K:ℕ):ℕ:=(finite_boxAround (0:Site) (K+1)).toFinset.card

theorem uniform_chart_count (K m:ℕ)(x y:Site):
    Fintype.card (halfIndices K m x y)≤maxRooms K:=by
  let B:Finset Site:=(finite_boxAround (0:Site) (K+1)).toFinset
  let f:halfIndices K m x y→B:=fun j=>⟨j.val,(finite_boxAround (0:Site) (K+1)).mem_toFinset.mpr j.property.1⟩
  have inj:Function.Injective f:=by
    intro a b eq
    apply Subtype.ext
    exact congrArg (fun u:B=>u.val) eq
  have bound:=Fintype.card_le_of_injective f inj
  simpa only [B,maxRooms,Fintype.card_coe] using bound

theorem outer_chart {K m:ℕ}(x y:Site)(awayX:x.1+6*(m:ℤ)<(2*K+1:ℤ)*m)
    (awayY:y.1+6*(m:ℤ)<(2*K+1:ℤ)*m):Nonempty (halfIndices K m x y):=by
  let j:Site:=(K,0)
  have near:latticeDist 0 j≤K+1:=by
    change max ((K:ℤ)-0).natAbs (0-0:ℤ).natAbs≤K+1
    simp
  have wide (z:Site)(away:z.1+6*(m:ℤ)<(2*K+1:ℤ)*m):3*(2*m)<latticeDist (halfGrid m j) z:=by
    change 3*(2*m)<max (z.1-(2*(K:ℤ)+1)*m).natAbs (z.2-(2*0+1)*m).natAbs
    omega
  exact ⟨⟨j,belongs_half.mpr ⟨near,wide x awayX,wide y awayY⟩⟩⟩

#print axioms uniform_chart_count
#print axioms outer_chart
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
