import KiwiLean.R404.Dec26SharpPortStability
/-! One-sided comparison under enlargement of the observation rooms.
A white path never loses its interior witness: only the two displaced
terminal segments can be missed, priced on the larger original board.
Any common increasing Boolean programme obeys the same inclusion. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.SingleMove
open Set MeasureTheory RimRead
open scoped Classical
noncomputable section

theorem enlarge_both_terminals {D D' P P' Q Q':Rect}{r:ℕ}(room:D.sites⊆D'.sites)
    (start:P.sites⊆(P'.grow r).sites)(finish:Q.sites⊆(Q'.grow r).sites)
    {ω:Config}(out:ω∉charge D' P' Q' r){b:Bool}(hit:linkRead D P Q b ω):
    linkRead D' P' Q' b ω:=by
  have eq:across (D'.sites∩{z|ω z=b}) (P'.grow r).sites (Q'.grow r).sites ↔ linkRead D' P' Q' b ω:=
    not_not.mp (fun bad=>out ⟨b,bad⟩)
  obtain ⟨x,ax,y,byy,w⟩:=hit
  have inc:D.sites∩{z|ω z=b}⊆D'.sites∩{z|ω z=b}:=fun _ z=>⟨room z.1,z.2⟩
  exact eq.mp ⟨x,start ax,y,finish byy,w.mono inc⟩

theorem increasing_read_enlargement {I:Type*}(D D' P P' Q Q':I→Rect)(r:I→ℕ)(color:I→Bool)
    (prog:(I→Prop)→Prop)(mono:∀A B,(∀i,A i→B i)→prog A→prog B)
    (room:∀i,(D i).sites⊆(D' i).sites)(start:∀i,(P i).sites⊆((P' i).grow (r i)).sites)
    (finish:∀i,(Q i).sites⊆((Q' i).grow (r i)).sites):
    {ω:Config|prog (fun i=>linkRead (D i) (P i) (Q i) (color i) ω) ∧
       ¬prog (fun i=>linkRead (D' i) (P' i) (Q' i) (color i) ω)}⊆⋃i,charge (D' i) (P' i) (Q' i) (r i):=by
  rintro ω ⟨old,fail⟩
  by_contra outside
  apply fail
  apply mono _ _ _ old
  intro i
  exact enlarge_both_terminals (room i) (start i) (finish i) (fun u=>outside (mem_iUnion.mpr ⟨i,u⟩))

/-- If the complements of two increasing path decisions are each
faithfully decoded by one increasing white programme, its one-sided
port estimate supplies the otherwise missing reverse comparison. -/
theorem signed_room_error {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (old new oldWhite newWhite:Set Ω){a b c d:ℝ}
    (forward:μ.real (old\new)≤a)(left:μ.real {ω|¬(ω∉old↔ω∈oldWhite)}≤b)
    (promote:μ.real (oldWhite\newWhite)≤c)(right:μ.real {ω|¬(ω∉new↔ω∈newWhite)}≤d):
    μ.real {ω|¬(ω∈old↔ω∈new)}≤a+b+c+d:=by
  let L:={ω|¬(ω∉old↔ω∈oldWhite)}
  let R:={ω|¬(ω∉new↔ω∈newWhite)}
  have sub:{ω|¬(ω∈old↔ω∈new)}⊆(((old\new)∪L)∪(oldWhite\newWhite))∪R:=by
    intro ω bad
    by_cases o:ω∈old <;> by_cases n:ω∈new <;> by_cases p:ω∈oldWhite <;> by_cases q:ω∈newWhite <;>
      simp_all [L,R]
  calc _≤μ.real ((((old\new)∪L)∪(oldWhite\newWhite))∪R):=measureReal_mono sub
       _≤μ.real (((old\new)∪L)∪(oldWhite\newWhite))+μ.real R:=measureReal_union_le .. 
       _≤(μ.real ((old\new)∪L)+μ.real (oldWhite\newWhite))+μ.real R:=
         add_le_add (measureReal_union_le ..) le_rfl
       _≤((μ.real (old\new)+μ.real L)+μ.real (oldWhite\newWhite))+μ.real R:=
         add_le_add (add_le_add (measureReal_union_le ..) le_rfl) le_rfl
       _≤_:=add_le_add (add_le_add (add_le_add forward left) promote) right

#print axioms enlarge_both_terminals
#print axioms increasing_read_enlargement
#print axioms signed_room_error
end
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.SingleMove
