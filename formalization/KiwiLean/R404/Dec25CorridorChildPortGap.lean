import KiwiLean.R404.Dec25CorridorCommonTerminals
import KiwiLean.R404.Dec25CorridorSeamOracle

/-! No new microscopic touch problem occurs when a seam introduces its
temporary terminal banks. For either child room, the gate is physically
separated from the old terminal, or a full line containing r+1 mesh
sites is common to both terminals in the child. In the latter case the
literal Bernoulli crossing already occurs except at cost 2^(-(r+1)).
No assumption is made about downstream correlations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory
open scoped Classical

def separatedAt (m:ℕ)(P Q:Set Site):Prop:=
  ∀a∈P,∀b∈Q,m<latticeDist a b

def portLine (c:Site)(r:ℕ):Finset Site:=
  (Finset.range (r+1)).image (fun j:ℕ=>(c.1,c.2+(j:ℤ)))

theorem portLine_card (c:Site)(r:ℕ):(portLine c r).card=r+1:=by
  suffices Function.Injective (fun j:ℕ=>(c.1,c.2+(j:ℤ))) by
    rw [portLine,Finset.card_image_of_injective _ this,Finset.card_range]
  intro i j h
  have :=congrArg Prod.snd h
  change c.2+(i:ℤ)=c.2+(j:ℤ) at this
  omega

theorem portLine_same_rail {c:Site}{r:ℕ}{z:Site}(h:z∈portLine c r):
    z.1=c.1 ∧ z∈boxAround c r:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  have a:= Finset.mem_range.mp hi
  refine ⟨rfl,?_⟩
  rw [boxAround_eq_prod]
  change (c.1-(r:ℤ)≤c.1 ∧ c.1≤c.1+r) ∧ c.2-r≤c.2+i ∧ c.2+i≤c.2+r
  omega

theorem buffered_gate_gap {P:Set Site}{c:Site}{h r m:ℕ}
    (wide:r+m≤h)(safe:Disjoint P (boxAround c h)):separatedAt m P (boxAround c r):=by
  intro a pa b g
  have ge:¬latticeDist c a≤h:=fun hit=>disjoint_left.mp safe pa hit
  have sm:latticeDist c b≤r:=g
  have tri:=latticeDist_triangle c b a
  rw [latticeDist_comm b a] at tri
  omega

theorem child_port_dichotomy {p:Set.Icc (0:ℝ) 1}(half:(p:ℝ)=1/2)
    {D P:Set Site}{lo hi:ℤ}(wl:lo≤hi)(b e:Bool){c:Site}(on:c.1=rail lo hi e)
    {r h m:ℕ}(wide:r+m≤h)(buf:boxAround c r⊆D)
    (safe:boxAround c r⊆P ∨ Disjoint P (boxAround c h)):
    separatedAt m P (boxAround c r) ∨ ∀ col:Bool,
      (siteLaw p).real {u|¬across ((D∩room lo hi b)∩{z|u z=col}) P (boxAround c r)}
        ≤ (1/2:ℝ)^(r+1) :=by
  rcases safe with contain|apart
  · right
    intro col
    rw [←portLine_card c r]
    apply overlapping_banks half
    intro z hz
    obtain ⟨zx,hit⟩:=portLine_same_rail hz
    refine ⟨⟨buf hit,?_⟩,contain hit,hit⟩
    cases b <;> cases e <;> simp_all [room,rail]
  exact Or.inl (buffered_gate_gap wide apart)

#print axioms buffered_gate_gap
#print axioms child_port_dichotomy
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
