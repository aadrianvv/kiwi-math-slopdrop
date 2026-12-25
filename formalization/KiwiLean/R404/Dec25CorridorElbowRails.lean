import KiwiLean.R404.Dec25CorridorLatchedRead
import KiwiLean.R404.Dec25CorridorCrossCover

/-! A three-quadrant window has a deterministic true-rectangle decision
procedure. Its regular gates are just two rows; its exceptions are the
single reflex vertex and one tip per transverse boundary level per row. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set
open scoped Classical

def elbowBaseDomain (U:Rect)(c:Site)(q:Quadrant):Set Site:=
  U.sites∩(elbowRoom c q false∪elbowRoom c q true)
def elbowLevels (c:Site)(q:Quadrant)(s:ℕ)(b:Bool):ℤ:=
  if b then exitLevel q.2 (shiftedCut c q s).2 else exitLevel q.1 (shiftedCut c q s).1
def elbowExtra (T:Bool→Finset ℤ)(c:Site)(q:Quadrant)(s:ℕ)(b:Bool):Finset ℤ:=
  insert (axisCoord b (shiftedCut c q s)) (T b)
abbrev ElbowTip (T:Bool→Finset ℤ)(c:Site)(q:Quadrant)(s:ℕ):=
  Option (CrossTip (elbowExtra T c q s))
def elbowTipSite (T:Bool→Finset ℤ)(c:Site)(q:Quadrant)(s:ℕ):ElbowTip T c q s→Site
  | none => elbowVertex c q
  | some i => crossCorner (elbowLevels c q s) _ i

private theorem elbowExtras_include (T:Bool→Finset ℤ)(c:Site)(q:Quadrant)(s:ℕ):
    ∀b,T b⊆elbowExtra T c q s b:=fun _ _ h=>Finset.mem_insert_of_mem h

private theorem cross_on {c:Site}{q:Quadrant}{s r n:ℕ}(base:Bool→ℤ)(i:Bool×Fin n):
    elbowRail (shiftedCut c q s) q i.1 (crossCenter (elbowLevels c q s) base r i):=by
  rcases i with ⟨b,j⟩
  cases b <;> rfl

private theorem level_eq {c z:Site}{q:Quadrant}{s:ℕ}{b:Bool}(cut:elbowDepth c q b z=(s:ℤ)):
    axisCoord b z=elbowLevels c q s b:=by
  have t:=(shiftedCut_rail c q s b z).mp cut
  cases b <;> exact t

private theorem cross_remote {D:Set Site}{c:Site}{q:Quadrant}{s r w n:ℕ}
    {T:Bool→Finset ℤ}{base:Bool→ℤ}(i:CrossI (elbowLevels c q s) base r w n (elbowExtra T c q s) D):
    crossCenter (elbowLevels c q s) base r i.val∉boxAround (shiftedCut c q s) w:=by
  intro near
  have cut:=i.property.2 _ (Finset.mem_insert_self (axisCoord (!i.val.1) (shiftedCut c q s)) _)
  rw [boxAround_eq_prod] at near
  obtain ⟨⟨xl,xh⟩,yl,yh⟩:=near
  generalize hp:crossCenter (elbowLevels c q s) base r i.val=p at cut xl xh yl yh
  cases b:i.val.1 <;> simp only [b,Bool.not_false,Bool.not_true,axisCoord,
    Bool.false_eq_true,ite_true,ite_false] at cut <;> omega

theorem elbow_level_read
    (U:Rect)(c:Site)(q:Quadrant)(T:Bool→Finset ℤ)(base:Bool→ℤ)
    (r h s a H n:ℕ)(sp:0<s)(rw':r≤r+h+2)(ra:r+(r+h+2)≤a)(sa:s+1≤a)
    (X P Q:Set Site)
    (fixed:FixedBy (T false) (T true) (elbowBaseDomain U c q))
    (p:FixedBy (T false) (T true) P)(q':FixedBy (T false) (T true) Q)
    (normal:∀b,offLevels (T b) (elbowLevels c q s b) (r+h+2))
    (span:∀b z,z∈U.sites→base b≤axisCoord (!b) z ∧ axisCoord (!b) z<base b+((n*r:ℕ):ℤ))
    (pos:0<r)
    (clear:CornerClear X (fun j=>boxAround (elbowTipSite T c q s j) a)
                            (fun j=>boxAround (elbowTipSite T c q s j) H))
    (gap:∀z∈P,∀v∈Q,2*H<latticeDist z v)
    (glue:Relay ((elbowBaseDomain U c q)∩X)
      (fun i:CrossI (elbowLevels c q s) base r (r+h+2) n (elbowExtra T c q s) (elbowBaseDomain U c q)=>
        boxAround (crossCenter (elbowLevels c q s) base r i.val) r)
      (fun i=>boxAround (crossCenter (elbowLevels c q s) base r i.val) h)):
    across (elbowBaseDomain U c q∩X) P Q ↔ read (fun b=>(elbowRect U c q b).sites∩X) P Q
      (fun i:CrossI (elbowLevels c q s) base r (r+h+2) n (elbowExtra T c q s) (elbowBaseDomain U c q)=>
        boxAround (crossCenter (elbowLevels c q s) base r i.val) r) (fun i=>i.val.1):=by
  let L:=elbowLevels c q s
  let E:=elbowExtra T c q s
  let D:=elbowBaseDomain U c q
  let w:=r+h+2
  have sub:=elbowExtras_include T c q s
  apply interior_latch_read U c q X P Q (fun i:CrossI L base r w n E D=>crossCenter L base r i.val)
    (fun i=>i.val.1) (elbowTipSite T c q s) r h s a H sp none rfl sa
  · exact fun i=>cross_on base i.val
  · exact fun i=>cross_remote i
  · intro b z uz dep other
    have d1:z∈elbowRoom c q b:=(depth_half ..).mpr (by omega)
    have zd:z∈D:=⟨uz,by cases b <;> first | exact .inl d1 | exact .inr d1⟩
    obtain (h|⟨i,hit⟩):=cross_cover_from_levels sub fixed normal pos rw' b z zd (level_eq dep) (span b z uz)
    · exact .inl h
    · exact .inr ⟨some i,(show latticeDist _ z≤r+w from hit).trans ra⟩
  · exact clear
  · exact bank_gap_of_far _ gap
  · exact cross_terminal_safe sub p normal rw' (by omega)
  · exact cross_terminal_safe sub q' normal rw' (by omega)
  · exact glue

#print axioms elbow_level_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
