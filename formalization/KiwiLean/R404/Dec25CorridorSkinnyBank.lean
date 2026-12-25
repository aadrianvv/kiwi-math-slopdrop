import KiwiLean.R404.Dec25CorridorLiteralSideStrip

/-! If the enclosing rectangle leaves less than a wall collar above a
terminal segment then an arm which misses the segment cannot approach
from the far bank through this channel except via one of its two ends.
Unlike a generic narrow-strip estimate this is deterministic and has no
cost proportional to the length of the segment. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set

private theorem edge_steps {x y:Site}(h:adjacent x y):
    x.1≤y.1+1 ∧ y.1≤x.1+1 ∧ x.2≤y.2+1 ∧ y.2≤x.2+1:=by
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · have := abs_le.mp a.le;omega
  · have := abs_le.mp b.le;omega
  · have := abs_le.mp b.le;omega

private theorem end_box {j k:ℤ}{z:Site}{v:ℕ}(x:j-(v:ℤ)≤z.1 ∧ z.1≤j+v)
    (y:k-(v:ℤ)≤z.2 ∧ z.2≤k+v):z∈boxAround (j,k) v:=by
  rw [boxAround_eq_prod]
  exact ⟨x,y⟩

theorem skinny_segment_read {l h k:ℤ}{r t:ℕ}{D P W:Set Site}
    (roof:∀z∈D,l≤z.1→z.1≤h→z.2≤k+((t:ℤ)+2))
    (far:∀a∈P,∀x:ℤ,l≤x→x≤h→a∉boxAround (x,k) (t+2))
    (hit:across (D∩W) P (aboveStrip l h k r)):
    across (D∩W) P (flatSide l h k) ∨ ∃c∈sideEnds l h k,across W (boxAround c (t+2+r)) P:=by
  obtain ⟨a,pa,x,⟨left,right,low,high⟩,walk⟩:=hit
  have corner {j:ℤ} (hj:(j,k)∈sideEnds l h k) {z:Site}(w:Walk (D∩W) a z)
      (lo:j-((t+2+r:ℕ):ℤ)≤z.1)(hi:z.1≤j+((t+2+r:ℕ):ℤ))
      (yl:k-((t+2+r:ℕ):ℤ)≤z.2)(yu:z.2≤k+((t+2+r:ℕ):ℤ)):
      ∃c∈sideEnds l h k,across W (boxAround c (t+2+r)) P:=
    ⟨(j,k),hj,z,end_box ⟨lo,hi⟩ ⟨yl,yu⟩,a,pa,w.symm.mono inter_subset_right⟩
  have start:(l,k)∈sideEnds l h k:=Finset.mem_insert_self ..
  have stop:(h,k)∈sideEnds l h k:=Finset.mem_insert_of_mem (by simp)
  by_cases xl:x.1<l
  · exact .inr (corner start walk (by omega) (by omega) (by omega) (by omega))
  by_cases xh:h<x.1
  · exact .inr (corner stop walk (by omega) (by omega) (by omega) (by omega))
  by_cases xe:x.2=k
  · exact .inl ⟨a,pa,x,⟨by omega,by omega,xe⟩,walk⟩
  let S:Set Site:={z|l≤z.1 ∧ z.1≤h ∧ k<z.2}
  have xs:x∈S:=⟨by omega,by omega,by omega⟩
  rcases walk.symm.stay_or_first_exit xs with all|⟨i,j,pre,edge,jw,jo⟩
  · obtain ⟨al,ah,ab⟩:=all.target_mem.2
    have top:=roof a walk.1.1 al ah
    exact (far a pa a.1 al ah (end_box ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)).elim
  have toI:=walk.trans (pre.mono inter_subset_left)
  obtain ⟨ix,ix',iy⟩:=pre.target_mem.2
  obtain ⟨p,q,v,v'⟩:=edge_steps edge
  have it:=roof i toI.target_mem.1 ix ix'
  by_cases jx:j.1<l
  · exact .inr (corner start toI (by omega) (by omega) (by omega) (by omega))
  by_cases jh:h<j.1
  · exact .inr (corner stop toI (by omega) (by omega) (by omega) (by omega))
  have jy:j.2≤k:=le_of_not_gt (fun z=>jo ⟨by omega,by omega,z⟩)
  exact .inl ⟨_,pa,j,⟨by omega,by omega,by omega⟩,toI.tail edge jw⟩

#print axioms skinny_segment_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam

