import KiwiLean.R404.Dec26CompiledPositiveAtlas
import KiwiLean.R404.Dec26GrowingObservationRoom
/-! The finite signed homology detector survives one-sided enlargement of
the original board. Integer winding labels do not change: only literal
geometry flags and monotone open-connection input bits are tested. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem atom_leg_enlarges {ρ:Type*}{N:ℕ}(D P Q D' P' Q':Rect)(cent:ρ→ Site)(d r h k k':ℕ)
    {T U:Atom ρ N→ Prop}(board:D.sites⊆D'.sites)
    (clear:∀j,let V:=Rect.box (cent j) (2*d);clearRoom V D P Q k→ clearRoom V D' P' Q' k')
    (outside:∀j (i:Port ρ N),let V:=Rect.box (cent j) (2*d);
      outsideBit V D cent d r i→ outsideBit V D' cent d r i)
    (side:∀j s,let V:=Rect.box (cent j) (2*d);openSide V D s→ openSide V D' s)
    (lift:∀v,T v→ U v)(e:ChartLeg ρ N):
    atomLeg D P Q cent d r h k T e→ atomLeg D' P' Q' cent d r h k' U e:=by
  let V:=Rect.box (cent e.1) (2*d)
  have inside (i:Port ρ N)(p:interiorGate D cent d r h i):interiorGate D' cent d r h i:=
    p.trans board
  unfold atomLeg
  dsimp only
  intro was
  by_cases old:clearRoom V D P Q k
  · have now:=clear e.1 old
    dsimp only [V] at old now
    rw [ite_eq_left old] at was
    rw [ite_eq_left now]
    rcases was with ⟨s,t,a,b,z⟩|⟨a,b⟩
    · exact Or.inl ⟨s,t,inside _ a,inside _ b,lift _ z⟩
    right
    constructor
    · rcases a with x|⟨s,t,p,act,z⟩
      · exact Or.inl (outside _ _ x)
      exact Or.inr ⟨s,t,inside _ p,side _ _ act,lift _ z⟩
    rcases b with x|⟨s,t,p,act,z⟩
    · exact Or.inl (outside _ _ x)
    exact Or.inr ⟨s,t,inside _ p,side _ _ act,lift _ z⟩
  dsimp only [V] at old
  rw [ite_eq_right old] at was
  have a:=outside e.1 _ was.1
  have b:=outside e.1 _ was.2
  split
  · exact Or.inr ⟨Or.inl a,Or.inl b⟩
  exact ⟨a,b⟩

theorem read_program_enlarges {ρ:Type*}{N:ℕ}(D P Q D' P' Q':Rect)(cent:ρ→ Site)(d r h k k':ℕ)
    (x y:Site){T U:Atom ρ N→ Prop}(board:D.sites⊆D'.sites)
    (clear:∀j,let V:=Rect.box (cent j) (2*d);clearRoom V D P Q k→ clearRoom V D' P' Q' k')
    (outside:∀j (i:Port ρ N),let V:=Rect.box (cent j) (2*d);
      outsideBit V D cent d r i→ outsideBit V D' cent d r i)
    (side:∀j s,let V:=Rect.box (cent j) (2*d);openSide V D s→ openSide V D' s)
    (lift:∀v,T v→ U v):
    readProgram D P Q cent d r h k x y T→ readProgram D' P' Q' cent d r h k' x y U:=by
  apply loopVote_positive
  rintro e ⟨ok,yes⟩
  exact ⟨ok,atom_leg_enlarges _ _ _ _ _ _ _ _ _ _ _ _ board clear outside side lift e yes⟩

#print axioms atom_leg_enlarges
#print axioms read_program_enlarges
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
