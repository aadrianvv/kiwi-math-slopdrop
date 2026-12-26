import KiwiLean.R404.RingRoughWallDomain

/-! Positive disk amplitude from increasing two-terminal path prices
with long, separated rectangular terminals. Clipping is exact and all
relative wall orders stabilize. Only the indicated countable subfamily
of these probes enters the argument. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def required (M : PortalCutoff) := needed (portals (fun _ => 0) M ∪ panels)

def PunchedSignal (E : Signal) : Prop :=
  ∃ (H : Probe) (d : ℚ) (p q : Tile), Punched H ∧ Coherent (grid d) H ∧
    p ∈ H.P ∧ q ∈ H.Q ∧ (∀ n, (p n).sites ⊆ sites H.D n ∧ (q n).sites ⊆ sites H.D n) ∧
    Live p ∧ Live q ∧ Long p ∧ Long q ∧ Remote p q ∧ H.vote p q = E

theorem required_punched {M : PortalCutoff} {E : Signal} (mem : E ∈ required M) :
    PunchedSignal E := by
  obtain ⟨H,⟨yes,small⟩,p,hp,q,hq,⟨_,one,two⟩,rfl⟩ := mem
  have shape : Punched H := yes.elim portal_punched panel_punched
  obtain ⟨d,h⟩ := yes.elim coherent_portals coherent_panels
  have a := h.crop.2.1 p hp
  have b := h.crop.2.2 q hq
  have lp := a.live one
  have lq := b.live two
  have gap : Remote p q := by
    rcases yes with hr | hs
    · exact portal_remote hr hp hq
    rcases a.gap b lp lq with far|close
    · exact far
    simp only [panels,mem_iUnion,mem_range] at hs
    obtain ⟨k,i,clear,T,j,rfl⟩ := hs
    exact (small (near_panel clear T j hp hq close)).elim
  exact ⟨H.crop,d,p,q,shape,h.crop,hp,hq,
    fun n => ⟨fun _ hx => (cropped hp n hx).2,fun _ hy => (cropped hq n hy).2⟩,
    lp,lq,gap.long a lp one,gap.symm.long b lq two,gap,rfl⟩

theorem PunchedSignal.increasing {E : Signal} (h : PunchedSignal E) (n : ℕ) :
    Monotone (fun ω => ω ∈ E n) := by
  obtain ⟨H,_,p,q,_,_,_,_,_,_,_,_,_,_,rfl⟩ := h
  exact H.increasing p q n

theorem required_countable (M : PortalCutoff) : (required M).Countable := by
  have ct : (portals (fun _ => 0) M ∪ panels).Countable := by
    apply Countable.union
    · unfold portals
      repeat' refine countable_iUnion (fun _ => ?_)
      exact countable_range _
    unfold panels
    repeat' refine countable_iUnion (fun _ => ?_)
    exact countable_range _
  let f (H : Probe) := (H.crop.P ×ˢ H.crop.Q).image (fun t => H.crop.vote t.1 t.2)
  apply (ct.biUnion (t:=fun H _ => (↑(f H) : Set Signal)) (fun H _ => (f H).finite_toSet.countable)).mono
  rintro E ⟨H,⟨h,_⟩,p,hp,q,hq,_,rfl⟩
  exact mem_iUnion₂.mpr ⟨H,h,Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩⟩

end Banks
open Banks

def SeparatedPrices := ∃ M, PositivePrices (required M)

theorem SeparatedPrices.paths (prices : SeparatedPrices) : IntegerPathPrices := by
  obtain ⟨_,ok⟩ := prices
  exact needed_angular ok

theorem sharp_of_separated_prices (charts : DomainCharts) (read : SeparatedPrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_integer_paths charts read.paths

#print axioms Banks.required_punched
#print axioms Banks.required_countable
#print axioms sharp_of_separated_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
