import KiwiLean.R404.Dec26SignedGridRead
import KiwiLean.R404.Dec26TransverseHalfGrid
import KiwiLean.R404.TriangularArmTranslation
/-! An actual finite transverse, tip-free cover at the SAME large
mesh. Moving both tips and the sites back by the actual half-cell
is a lattice translation, not a resampling. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def halfShift (m:ℕ):Site:=(m,m)
theorem half_eq_shift (m:ℕ)(j:Site):halfGrid m j=halfShift m+node (2*m) j:=by
  ext <;> simp only [halfGrid,halfShift,node,Prod.fst_add,Prod.snd_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring

def halfIndices (K m:ℕ)(x y:Site):Set Site:=indices K (2*m) (x-halfShift m) (y-halfShift m)
instance halfFinite (K m:ℕ)(x y:Site):Fintype (halfIndices K m x y):=room_finiteness .. 
def halfCenter (K m:ℕ)(x y:Site)(j:halfIndices K m x y):Site:=halfGrid m j.val

theorem shift_dist (u v t:Site):latticeDist (u-t) (v-t)=latticeDist u v:=by
  have eq:=latticeDist_add_left t (u-t) (v-t)
  rw [show t+(u-t)=u by abel,show t+(v-t)=v by abel] at eq
  exact eq.symm

theorem half_cover {K m:ℕ}(mp:0<m){x y z:Site}
    (bound:latticeDist (halfShift m) z≤K*(2*m))
    (away:4*(2*m)<latticeDist z x ∧ 4*(2*m)<latticeDist z y):
    ∃j:halfIndices K m x y,z∈boxAround (halfCenter K m x y j) (2*m):=by
  let t:=halfShift m
  have within:latticeDist 0 (z-t)≤K*(2*m):=by
    simpa only [sub_self] using ((shift_dist t z t).symm ▸ bound :
       latticeDist (t-t) (z-t)≤K*(2*m))
  obtain ⟨j,cover⟩:=actual_cover (Nat.mul_pos (by decide:0<2) mp) within
    ((shift_dist z x t).symm ▸ away.1) ((shift_dist z y t).symm ▸ away.2)
  refine ⟨j,?_⟩
  change latticeDist (halfGrid m j.val) z≤2*m
  rw [half_eq_shift]
  have atz:t+(z-t)=z:=by abel
  rw [←atz,latticeDist_add_left]
  exact cover

theorem half_tip_clear {K m:ℕ}{x y:Site}(j:halfIndices K m x y):
    3*(2*m)<latticeDist (halfCenter K m x y j) x ∧ 3*(2*m)<latticeDist (halfCenter K m x y j) y:=by
  change 3*(2*m)<latticeDist (halfGrid m j.val) x ∧ 3*(2*m)<latticeDist (halfGrid m j.val) y
  rw [half_eq_shift]
  have left (a:Site):latticeDist (halfShift m+node (2*m) j.val) a = latticeDist (node (2*m) j.val) (a-halfShift m):=by
    have e:halfShift m+(a-halfShift m)=a:=by abel
    have tr:=latticeDist_add_left (halfShift m) (node (2*m) j.val) (a-halfShift m)
    rw [e] at tr
    exact tr
  exact ⟨(left x).symm ▸ j.property.2.1,(left y).symm ▸ j.property.2.2⟩

#print axioms half_cover
#print axioms half_tip_clear
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

