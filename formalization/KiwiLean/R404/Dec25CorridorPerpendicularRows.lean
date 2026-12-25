import KiwiLean.R404.Dec25CorridorRailGeometry
import KiwiLean.R404.Dec25CorridorElbowGeometry

/-! Explicit sampling of one vertical and one horizontal seam. A blocked
regular sample is within r+w of ONE intersection with an old cut, not
an extra exceptional event for every bin. The position is indexed by the
same Bool × Fin n on every mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set
open scoped Classical

def axisCoord (b:Bool)(z:Site):ℤ:=if b then z.2 else z.1
def rowPoint (b:Bool)(v t:ℤ):Site:=if b then (t,v) else (v,t)
def crossCenter (lev base:Bool→ℤ)(r:ℕ){n:ℕ}(i:Bool×Fin n):Site:=
  rowPoint i.1 (lev i.1) (base i.1+(i.2.val:ℤ)*r)

private theorem one_axis_bin {n r:ℕ}{x B:ℤ}(pos:0<r)(low:B≤x)(high:x<B+(n*r:ℕ)):
    ∃j:Fin n,(x-(B+(j.val:ℤ)*r)).natAbs≤r:=by
  obtain ⟨i,_,cover⟩:=row_cover (lo:=0) (hi:=0) (r:=r) (z:=(0,x)) (b:=false) pos (by rfl) low high
  exact ⟨i.2,(le_max_right _ _).trans (show max _ (x-(B+(i.2.val:ℤ)*r)).natAbs≤r from cover)⟩

theorem perpendicular_cover {n r:ℕ}(lev base:Bool→ℤ)(b:Bool)(x:Site)
    (pos:0<r)(cut:axisCoord b x=lev b)(low:base b≤axisCoord (!b) x)
    (high:axisCoord (!b) x<base b+(n*r:ℕ)):
    ∃i:Bool×Fin n,i.1=b ∧ x∈boxAround (crossCenter lev base r i) r:=by
  obtain ⟨j,near⟩:=one_axis_bin pos low high
  refine ⟨(b,j),rfl,?_⟩
  cases b
  · change x.1=lev false at cut
    change max (x.1-lev false).natAbs (x.2-(base false+(j.val:ℤ)*r)).natAbs≤r
    simpa only [cut,sub_self,Int.natAbs_zero,zero_le,max_eq_right] using (show (x.2-(base false+(j.val:ℤ)*r)).natAbs≤r from near)
  · change x.2=lev true at cut
    change max (x.1-(base true+(j.val:ℤ)*r)).natAbs (x.2-lev true).natAbs≤r
    simpa only [cut,sub_self,Int.natAbs_zero,zero_le,max_eq_left] using (show (x.1-(base true+(j.val:ℤ)*r)).natAbs≤r from near)

def crossActive {n:ℕ}(lev base:Bool→ℤ)(r w:ℕ)(T:Bool→Finset ℤ)(D:Set Site)(i:Bool×Fin n):Prop:=
  crossCenter lev base r i∈D ∧ offLevels (T (!i.1)) (axisCoord (!i.1) (crossCenter lev base r i)) w

abbrev CrossI (lev base:Bool→ℤ)(r w n:ℕ)(T:Bool→Finset ℤ)(D:Set Site):=
  {i:Bool×Fin n//crossActive lev base r w T D i}

theorem cross_clear {n w r:ℕ}{lev base:Bool→ℤ}{T:Bool→Finset ℤ}{D:Set Site}
    (clear:∀b,offLevels (T b) (lev b) w) (i:CrossI lev base r w n T D):
    offLevels (T false) (crossCenter lev base r i.val).1 w ∧
    offLevels (T true) (crossCenter lev base r i.val).2 w:=by
  rcases i with ⟨⟨b,j⟩,active⟩
  cases b
  · exact ⟨clear false,active.2⟩
  · exact ⟨active.2,clear true⟩

abbrev CrossTip (T:Bool→Finset ℤ):=Σ b:Bool,{y:ℤ//y∈T (!b)}
def crossCorner (lev:Bool→ℤ)(T:Bool→Finset ℤ)(v:CrossTip T):Site:=
  rowPoint v.1 (lev v.1) v.2.val

theorem cross_exception {n r w:ℕ}{lev base:Bool→ℤ}{T:Bool→Finset ℤ}
    (v:Bool×Fin n)(x:Site)(cut:axisCoord v.1 x=lev v.1)
    (small:x∈boxAround (crossCenter lev base r v) r)
    (bad:¬offLevels (T (!v.1)) (axisCoord (!v.1) (crossCenter lev base r v)) w):
    ∃t:CrossTip T,x∈boxAround (crossCorner lev T t) (r+w):=by
  obtain ⟨e,he,low,high⟩:=
    (show ∃e∈T (!v.1),axisCoord (!v.1) (crossCenter lev base r v)-(w:ℤ)≤e ∧
      e≤axisCoord (!v.1) (crossCenter lev base r v)+(w:ℤ) by
      simpa only [offLevels,not_forall,Classical.not_imp,not_or,not_lt,exists_prop] using bad)
  refine ⟨⟨v.1,⟨e,he⟩⟩,?_⟩
  rw [boxAround_eq_prod] at small ⊢
  obtain ⟨⟨xl,xh⟩,yl,yh⟩:=small
  rcases v with ⟨b,j⟩
  cases b <;> simp only [axisCoord,crossCenter,crossCorner,rowPoint,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_true,ite_false,Set.mem_prod,Set.mem_Icc,Nat.cast_add] at cut low high xl xh yl yh ⊢ <;> omega

#print axioms perpendicular_cover
#print axioms cross_clear
#print axioms cross_exception
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

