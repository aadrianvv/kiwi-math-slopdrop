import KiwiLean.R404.Dec25CorridorElbowGeometry
import KiwiLean.R404.Dec25CorridorCrossRoomWalk
import KiwiLean.R404.Dec25CorridorSeamCorners

/-! Primitive queries for an L-shaped punctured room need no theorem on
clusters in a nonconvex domain. The only room tests in this oracle are in
two literal lattice rectangles, for either axial cut direction. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set

def elbowRect (U:Rect)(c:Site)(q:Quadrant)(b:Bool):Rect:=
  if b then if q.2 then ⟨U.xlo,U.xhi,max U.ylo (c.2+1),U.yhi⟩
            else ⟨U.xlo,U.xhi,U.ylo,min U.yhi c.2⟩
  else if q.1 then ⟨max U.xlo (c.1+1),U.xhi,U.ylo,U.yhi⟩
       else ⟨U.xlo,min U.xhi c.1,U.ylo,U.yhi⟩

theorem elbow_rect_sites (U:Rect)(c:Site)(q:Quadrant)(b:Bool):
    (elbowRect U c q b).sites=U.sites∩elbowRoom c q b:=by
  ext z
  rcases q with ⟨u,v⟩
  cases b <;> cases u <;> cases v <;> simp [elbowRect,elbowRoom,Rect.sites,axialHalf] <;> omega

theorem elbow_oracle {I K:Type*} (U:Rect)(c:Site)(q:Quadrant)(X P Q:Set Site)
    (center:I→Site)(side:I→Bool)(tip:K→Site)(r h a H:ℕ)
    (vertex:K)(value:tip vertex=c)(nonempty:1≤a)
    (located:∀i,elbowRail c q (side i) (center i))
    (removed:∀i,center i∉boxAround c (r+h+2))
    (cover:∀ b x,x∈U.sites → x∈elbowRoom c q false → x∈elbowRoom c q true → elbowRail c q b x →
      (∃i,side i=b ∧ x∈boxAround (center i) r) ∨ ∃j,x∈boxAround (tip j) a)
    (clear:CornerClear X (fun j=>boxAround (tip j) a) (fun j=>boxAround (tip j) H))
    (gap:BankGap P Q (fun j=>boxAround (tip j) H))
    (ps:TerminalSafe P (fun i=>boxAround (center i) r) (fun i=>boxAround (center i) h))
    (qs:TerminalSafe Q (fun i=>boxAround (center i) r) (fun i=>boxAround (center i) h))
    (glue:Relay ((U.sites∩(elbowRoom c q false∪elbowRoom c q true))∩X)
      (fun i=>boxAround (center i) r) (fun i=>boxAround (center i) h)):
    across ((U.sites∩(elbowRoom c q false∪elbowRoom c q true))∩X) P Q ↔
      read (fun b=>(elbowRect U c q b).sites∩X) P Q (fun i=>boxAround (center i) r) side:=by
  let D:=(U.sites∩(elbowRoom c q false∪elbowRoom c q true))∩X
  have slice (b:Bool):D∩elbowRoom c q b=(elbowRect U c q b).sites∩X:=by
    rw [elbow_rect_sites]
    ext z
    cases b <;> simp only [D,mem_inter_iff,mem_union] <;> tauto
  have slices:(fun b=>D∩elbowRoom c q b)=(fun b=>(elbowRect U c q b).sites∩X):=funext slice
  rw [←slices]
  constructor
  · apply read_across_rooms
    · rintro x ⟨⟨_,l|r'⟩,_⟩
      · exact ⟨false,l⟩
      · exact ⟨true,r'⟩
    intro start sp z zp b x y left right xb adj yd out
    have opposite:y∈elbowRoom c q (!b):=by
      have yy:y∈elbowRoom c q false ∨ y∈elbowRoom c q true:=yd.1.2
      cases b <;> simp only [Bool.not_false,Bool.not_true] <;> tauto
    obtain ⟨rail,other⟩:=elbow_turn xb out opposite adj
    have avoid:=avoids_corner gap clear sp zp (left.mono (show D⊆X from inter_subset_right))
      (right.mono (show D⊆X from inter_subset_right))
    have xn:x∈elbowRoom c q (!b):=by
      rcases other with member|atVertex
      · exact member
      · apply False.elim (avoid vertex ?_)
        rw [value]
        exact (show latticeDist c x≤1 from atVertex).trans nonempty
    have both:x∈elbowRoom c q false ∧ x∈elbowRoom c q true:=by
      cases b <;> simp only [Bool.not_false,Bool.not_true] at xb xn <;> tauto
    refine ⟨xn,opposite,?_⟩
    rcases cover b x left.target_mem.1.1 both.1 both.2 rail with found|⟨j,jx⟩
    · exact found
    · exact (avoid j jx).elim
  · apply walk_of_read (fun _=>inter_subset_left) glue ps qs
    intro i j opp
    exact elbow_opposite_apart (located i) (opp ▸ located j) (removed i)

#print axioms elbow_oracle
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam

