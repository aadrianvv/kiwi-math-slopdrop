import KiwiLean.R404.Dec26EligibleSegmentAtoms
/-! An inactive shoulder is not queried on the original sample, including
when the chart lies flush with the board. The token can be suppressed
before any update that displaces the original board's wall. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def activeShoulder {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d:ℕ)(v:Atom ρ N):Prop:=
  match v.2.1 with
  | none => True
  | some _ => openSide (Rect.box (cent v.1.1) (2*d)) D v.2.2.2

theorem mask_inactive_wall {ρ:Type*}{N:ℕ}(D P Q:Rect)(cent:ρ→Site)(d r h k:ℕ)(x y:Site)
    (T:Atom ρ N→Prop):
    readProgram D P Q cent d r h k x y T ↔
      readProgram D P Q cent d r h k x y (fun v=>activeShoulder D cent d v ∧ T v):=by
  refine ⟨?_,program_mono D P Q cent x y (fun _ q=>q.2)⟩
  apply loopVote_positive
  intro e ad
  refine ⟨ad.1,?_⟩
  have old:=ad.2
  unfold atomLeg at old ⊢
  dsimp only at old ⊢
  split at old <;> rename_i f
  · rw [ite_eq_left f]
    rcases old with ⟨s,t,u,v,bit⟩|⟨a,b⟩
    · exact Or.inl ⟨s,t,u,v,True.intro,bit⟩
    right
    constructor
    · rcases a with out|⟨s,t,u,v,bit⟩
      · exact Or.inl out
      exact Or.inr ⟨s,t,u,v,v,bit⟩
    rcases b with out|⟨s,t,u,v,bit⟩
    · exact Or.inl out
    exact Or.inr ⟨s,t,u,v,v,bit⟩
  rwa [ite_eq_right f]

#print axioms mask_inactive_wall
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
