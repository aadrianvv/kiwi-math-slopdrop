import KiwiLean.R404.Dec25CorridorElbowOracle
import KiwiLean.R404.Dec25CorridorLatchedElbow

/-! The two large rectangles remain literal. Latching is used only to
prove completeness, whereas soundness uses gate relays in the original
L, so no fictitious independence or new colors are introduced. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set

def shiftedCut (c:Site)(q:Quadrant)(s:ℕ):Site:=
  (if q.1 then c.1+s else c.1-s,if q.2 then c.2+s else c.2-s)

theorem shiftedCut_rail (c:Site)(q:Quadrant)(s:ℕ)(b:Bool)(z:Site):
    elbowDepth c q b z=(s:ℤ) ↔ elbowRail (shiftedCut c q s) q b z:=by
  rcases q with ⟨u,v⟩
  cases b <;> cases u <;> cases v <;> simp [elbowDepth,axisDepth,elbowRail,shiftedCut,exitLevel] <;> omega

private theorem read_mono_rooms {I:Type*}{V W:Bool→Set Site}{P Q:Set Site}{p:I→Set Site}{side:I→Bool}
    (incl:∀b,V b⊆W b):read V P Q p side → read W P Q p side:=by
  have inc {b:Bool}{A B:Set Site}: across (V b) A B → across (W b) A B:=by
    rintro ⟨x,xa,y,yb,w⟩
    exact ⟨x,xa,y,yb,w.mono (incl b)⟩
  have lift {j:I}(h:Reach V P p side j):Reach W P p side j:=by
    induction h with
    | start w => exact .start (inc w)
    | hop _ h w ih => exact .hop ih h (inc w)
  rintro (⟨b,w⟩|⟨j,r,w⟩)
  · exact .inl ⟨b,inc w⟩
  · exact .inr ⟨j,lift r,inc w⟩

theorem interior_latch_read {I K:Type*}(U:Rect)(c:Site)(q:Quadrant)(X P Q:Set Site)
    (center:I→Site)(side:I→Bool)(tip:K→Site)(r h s a H:ℕ)(sp:0<s)
    (vertex:K)(value:tip vertex=elbowVertex c q)(corner:s+1≤a)
    (located:∀i,elbowRail (shiftedCut c q s) q (side i) (center i))
    (removed:∀i,center i∉boxAround (shiftedCut c q s) (r+h+2))
    (cover:∀ b x,x∈U.sites → elbowDepth c q b x=(s:ℤ) → (s:ℤ)≤elbowDepth c q (!b) x →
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
  constructor
  · intro crossing
    apply read_mono_rooms (V:=fun b=>D∩latchRoom c q s b)
    · intro b x hx
      rw [elbow_rect_sites]
      exact ⟨⟨hx.1.1.1,(depth_half ..).mpr hx.2.1⟩,hx.1.2⟩
    refine read_across_rooms (D:=D) (V:=latchRoom c q s) ?_ ?_ crossing
    · exact fun _ inD=>latch_cover sp inD.1.2
    intro start ss z zz b x y left right own edge iny out
    have avoid:=avoids_corner gap clear ss zz (left.mono (show D⊆X from inter_subset_right))
      (right.mono (show D⊆X from inter_subset_right))
    rcases latch_turn sp own out edge iny.1.2 with exc|⟨on,away,xn,yn⟩
    · apply False.elim (avoid vertex ?_)
      rw [value]
      exact (show latticeDist _ x≤s+1 from exc).trans corner
    refine ⟨xn,yn,?_⟩
    rcases cover b x left.target_mem.1.1 on away with yes|⟨j,hit⟩
    · exact yes
    · exact (avoid j hit).elim
  · refine walk_of_read ?_ glue ps qs ?_
    · intro b x hx
      rw [elbow_rect_sites] at hx
      refine ⟨⟨hx.1.1,?_⟩,hx.2⟩
      cases b
      · exact .inl hx.1.2
      · exact .inr hx.1.2
    intro i j opp
    exact elbow_opposite_apart (located i) (opp ▸ located j) (removed i)

#print axioms interior_latch_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam


