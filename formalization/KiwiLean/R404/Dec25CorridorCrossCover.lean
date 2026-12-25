import KiwiLean.R404.Dec25CorridorPerpendicularRows

/-! Regularity is only tested against the original walls in the longitudinal
direction. In the transverse direction we may remove additional tips,
including the crossing of the two rails. In particular removing that one tip
does not impose the impossible condition that a rail avoid its own level. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set
open scoped Classical

private theorem restrict_levels {S T:Finset ℤ}{x:ℤ}{w:ℕ}(sub:S⊆T)(o:offLevels T x w):offLevels S x w:=
  fun a h=>o a (sub h)

theorem cross_clear_limited {n w r:ℕ}{lev base:Bool→ℤ}{T U:Bool→Finset ℤ}
    (sub:∀b,T b⊆U b)(normal:∀b,offLevels (T b) (lev b) w) (i:Bool×Fin n)
    (tang:offLevels (U (!i.1)) (axisCoord (!i.1) (crossCenter lev base r i)) w):
    offLevels (T false) (crossCenter lev base r i).1 w ∧
    offLevels (T true) (crossCenter lev base r i).2 w:=by
  rcases i with ⟨b,j⟩
  cases b
  · exact ⟨normal false,restrict_levels (sub true) tang⟩
  · exact ⟨restrict_levels (sub false) tang,normal true⟩

theorem cross_cover_from_levels {n w r:ℕ}{lev base:Bool→ℤ}{T U:Bool→Finset ℤ}{D:Set Site}
    (sub:∀b,T b⊆U b)(d:FixedBy (T false) (T true) D)(normal:∀b,offLevels (T b) (lev b) w)
    (pos:0<r)(wr:r≤w)(b:Bool)(z:Site)(zd:z∈D)(on:axisCoord b z=lev b)
    (span:base b≤axisCoord (!b) z ∧ axisCoord (!b) z<base b+((n*r:ℕ):ℤ)):
    (∃ i : CrossI lev base r w n U D,i.val.1=b ∧ z∈boxAround (crossCenter lev base r i.val) r) ∨
    ∃ k:CrossTip U,z∈boxAround (crossCorner lev U k) (r+w):=by
  obtain ⟨i,ib,patch⟩:=perpendicular_cover lev base b z pos on span.1 span.2
  by_cases y:offLevels (U (!i.1)) (axisCoord (!i.1) (crossCenter lev base r i)) w
  · have ⟨xv,yv⟩:=cross_clear_limited sub normal i y
    have big:z∈boxAround (crossCenter lev base r i) w:=(show latticeDist _ z≤r from patch).trans wr
    exact .inl ⟨⟨i,(stable_tile d xv yv big).mp zd,y⟩,ib,patch⟩
  · exact .inr (cross_exception i z (ib.symm ▸ on) patch y)

theorem cross_buffer {n w r:ℕ}{lev base:Bool→ℤ}{T U:Bool→Finset ℤ}{D:Set Site}
    (sub:∀b,T b⊆U b)(d:FixedBy (T false) (T true) D)(normal:∀b,offLevels (T b) (lev b) w)
    (i:CrossI lev base r w n U D):boxAround (crossCenter lev base r i.val) w⊆D:=by
  obtain ⟨x,y⟩:=cross_clear_limited sub normal i.val i.property.2
  exact fun _ h=>(stable_tile d x y h).mpr i.property.1

theorem cross_terminal_safe {n w r h:ℕ}{lev base:Bool→ℤ}{T U:Bool→Finset ℤ}{D P:Set Site}
    (sub:∀b,T b⊆U b)(p:FixedBy (T false) (T true) P)(normal:∀b,offLevels (T b) (lev b) w)
    (rw':r≤w)(hw:h≤w):
    TerminalSafe P (fun i:CrossI lev base r w n U D=>boxAround (crossCenter lev base r i.val) r)
      (fun i=>boxAround (crossCenter lev base r i.val) h):=by
  intro i
  obtain ⟨x,y⟩:=cross_clear_limited sub normal i.val i.property.2
  have pass:∀z∈boxAround (crossCenter lev base r i.val) w,z∈P ↔ crossCenter lev base r i.val∈P:=
    fun _ g=>stable_tile p x y g
  by_cases hit:crossCenter lev base r i.val∈P
  · exact .inl (fun _ hz=>(pass _ ((show latticeDist _ _≤r from hz).trans rw')).mpr hit)
  · exact .inr (disjoint_left.mpr (fun z hz bd=>hit ((pass z ((show latticeDist _ _≤h from bd).trans hw)).mp hz)))

#print axioms cross_cover_from_levels
#print axioms cross_buffer
#print axioms cross_terminal_safe
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
