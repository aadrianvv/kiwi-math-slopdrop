import KiwiLean.R404.Dec26OrdinaryLegPrices
import KiwiLean.R404.Dec26FilteredContourCompletion
/-! An explicit graph compilation of the whole signed programme into a
monotone Boolean function of at most 48 positive single-colour segment
queries per possible leg. The same coefficient field and one original
configuration are shared by every atom. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

abbrev ChartLeg (ρ:Type*)(N:ℕ):=Atlas.Leg ρ (Port ρ N)
abbrev Atom (ρ:Type*)(N:ℕ):=ChartLeg ρ N × Option Bool × Side × Side
def atomBoard {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d:ℕ)(v:Atom ρ N):Rect:=
  meetRects (Rect.box (cent v.1.1) (2*d)) D
def atomPorts {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r:ℕ)(v:Atom ρ N):Rect×Rect:=
  let i:=v.1.2.1
  let j:=v.1.2.2
  let s:=v.2.2.1
  let t:=v.2.2.2
  match v.2.1 with
  | none => (bankPiece cent d r i s,bankPiece cent d r j t)
  | some false => (bankPiece cent d r i s,boardSide D t)
  | some true => (bankPiece cent d r j s,boardSide D t)

def observed {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r:ℕ)(ω:Config)(v:Atom ρ N):Prop :=
  SingleMove.linkRead (atomBoard D cent d v) (atomPorts D cent d r v).1 (atomPorts D cent d r v).2 true ω

def atomLeg {ρ:Type*}{N:ℕ}(D P Q:Rect)(cent:ρ→Site)(d r h k:ℕ)(T:Atom ρ N→Prop)(e:ChartLeg ρ N):Prop:=
  let V:=Rect.box (cent e.1) (2*d)
  let i:=e.2.1
  let j:=e.2.2
  let A:=outsideBit V D cent d r i
  let B:=outsideBit V D cent d r j
  if clearRoom V D P Q k then
    (∃s t,interiorGate D cent d r h i ∧ interiorGate D cent d r h j ∧ T (e,none,s,t)) ∨
    ((A ∨ ∃s t,interiorGate D cent d r h i ∧ openSide V D t ∧ T (e,some false,s,t)) ∧
     (B ∨ ∃s t,interiorGate D cent d r h j ∧ openSide V D t ∧ T (e,some true,s,t)))
  else A ∧ B

def readProgram {ρ:Type*}{N:ℕ}(D P Q:Rect)(cent:ρ→Site)(d r h k:ℕ)(x y:Site)(T:Atom ρ N→Prop):Prop:=
  let A:=wallAtlas D cent N d r h
  loopVote Atlas.legL Atlas.legR (A.legWeight x y) (fun e:ChartLeg ρ N=>A.feasible e ∧ atomLeg D P Q cent d r h k T e)

theorem leg_compiled {ρ:Type*}{N:ℕ}(D P Q:Rect)(cent:ρ→Site)(d r h k:ℕ)(e:ChartLeg ρ N)(ω:Config)
    (small:(Rect.box (cent e.1) (2*d)).smallFor D):
    (let A:=wallAtlas D cent N d r h
     across (panelSites (A.room e.1) D P Q k ω) (A.patch e.2.1) (A.patch e.2.2)) ↔
      atomLeg D P Q cent d r h k (observed D cent d r ω) e:=by
  let V:=Rect.box (cent e.1) (2*d)
  by_cases a:clearRoom V D P Q k
  · have eq:=clear_leg_fortyeight V D P Q cent d r h k e.2.1 e.2.2 ω small a
    exact eq.trans (by unfold atomLeg;dsimp only;rw [ite_eq_left a];rfl)
  have eq:=blocked_leg_deterministic V D P Q cent d r h k e.2.1 e.2.2 ω small a
  exact eq.trans (by unfold atomLeg;dsimp only;rw [ite_eq_right a])

theorem compiled_program {ρ:Type*}(D P Q:Rect)(cent:ρ→Site)(N d r h k:ℕ)(x y:Site)(ω:Config)
    (small:∀i,(Rect.box (cent i) (2*d)).smallFor D):
    (wallAtlas D cent N d r h).ordinaryVote D P Q k ω x y ↔
      readProgram (N:=N) D P Q cent d r h k x y (observed D cent d r ω):=by
  unfold readProgram Atlas.ordinaryVote
  dsimp only
  apply Iff.of_eq
  congr 1
  funext e
  apply propext
  exact and_congr_right (fun _=>leg_compiled D P Q cent d r h k e ω (small e.1))

theorem program_mono {ρ:Type*}{N d r h k:ℕ}(D P Q:Rect)(cent:ρ→Site)(x y:Site){T U:Atom ρ N→Prop}
    (lift:∀i,T i→U i):readProgram D P Q cent d r h k x y T → readProgram D P Q cent d r h k x y U:=by
  apply loopVote_positive
  intro e yes
  refine ⟨yes.1,?_⟩
  have before:=yes.2
  unfold atomLeg at before ⊢
  dsimp only at before ⊢
  split at before <;> rename_i f
  · rw [ite_eq_left f]
    rcases before with ⟨s,t,a,b,c⟩|⟨a,b⟩
    · exact Or.inl ⟨s,t,a,b,lift _ c⟩
    right
    constructor
    · rcases a with out|⟨s,t,i,j,v⟩
      · exact Or.inl out
      exact Or.inr ⟨s,t,i,j,lift _ v⟩
    rcases b with out|⟨s,t,i,j,v⟩
    · exact Or.inl out
    exact Or.inr ⟨s,t,i,j,lift _ v⟩
  rwa [ite_eq_right f]

theorem observation_count (ρ:Type*)[Fintype ρ](N:ℕ):Fintype.card (Atom ρ N)=Fintype.card (ChartLeg ρ N)*48:=by
  simp [Atom,Side,Fintype.card_prod]

#print axioms compiled_program
#print axioms program_mono
#print axioms observation_count
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
