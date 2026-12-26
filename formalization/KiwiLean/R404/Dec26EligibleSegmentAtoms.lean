import KiwiLean.R404.Dec26CompiledPositiveAtlas
import KiwiLean.R404.Dec26UnbiasedCap
/-! Atom selection for the colour reduction: superficially overlapping
relay probes or diagonal shoulder-to-itself queries need not be paid.
Every atom that can affect a legal edge reads DISJOINT primitive banks on
the actual source board, including cases flush with the outer wall. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def canRead {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r h:ℕ)(v:Atom ρ N):Prop:=
  (wallAtlas D cent N d r h).feasible v.1 ∧
  match v.2.1 with
  | none=>interiorGate D cent d r h v.1.2.1 ∧ interiorGate D cent d r h v.1.2.2
  | some false=>interiorGate D cent d r h v.1.2.1
  | some true=>interiorGate D cent d r h v.1.2.2

theorem on_bank_piece {ρ:Type*}{N:ℕ}(cent:ρ→Site)(d r:ℕ)(i:Port ρ N)(s:Side):
    (bankPiece cent d r i s).sites⊆bank cent d r i:=
  fun z q=>(bank_is_four cent d r i z).mpr ⟨s,q⟩

theorem directed_banks_apart {ρ:Type*}{N:ℕ}(cent:ρ→Site)(d r:ℕ)(pd:0<d){i j:Port ρ N}
    (chain:i.2.1=j.1):(Disjoint (bank cent d r i) (bank cent d r j)):=by
  apply disjoint_left.mpr
  intro u a b
  have starts:latticeDist (cent i.2.1) u≤d:=a.2.1
  have ends:latticeDist (cent j.1) u=2*d:=b.1
  rw [chain] at starts
  omega

theorem protected_interior {D:Rect}{c z:Site}{r H:ℕ}(inside:boxAround c H⊆D.sites)
    (margin:r<H)(hit:z∈boxAround c r):
    D.xlo<z.1 ∧ z.1<D.xhi ∧ D.ylo<z.2 ∧ z.2<D.yhi:=by
  obtain ⟨lx,hx,ly,hy⟩:=(box_contained D c H).mp inside
  change max (z.1-c.1).natAbs (z.2-c.2).natAbs≤r at hit
  omega

theorem eligible_atoms_disjoint {ρ:Type*}{N d r h:ℕ}(D:Rect)(cent:ρ→Site)(pd:0<d)
    (gap:r<h+2)(v:Atom ρ N)(yes:canRead D cent d r h v):
    Disjoint (atomPorts D cent d r v).1.sites (atomPorts D cent d r v).2.sites:=by
  obtain ⟨⟨j,i,l⟩,mode,s,t⟩:=v
  have shoulder (k:Port ρ N)(inner:interiorGate D cent d r h k):
      Disjoint (bankPiece cent d r k s).sites (boardSide D t).sites:=by
    apply disjoint_left.mpr
    intro z b wall
    have room:=protected_interior inner gap ((on_bank_piece cent d r k s b).2.2)
    rcases t with ⟨a,v⟩
    cases a <;> cases v <;> simp [boardSide,Rect.sites] at wall <;> omega
  rcases mode with _|flag
  · have legal:(i.2.1=j ∧ l.1=j) ∨ (l.2.1=j ∧ i.1=j):=yes.1
    change Disjoint (bankPiece cent d r i s).sites (bankPiece cent d r l t).sites
    have drop:Disjoint (bank cent d r i) (bank cent d r l):=by
      rcases legal with ⟨f,g⟩|⟨f,g⟩
      · exact directed_banks_apart cent d r pd (f.trans g.symm)
      exact (directed_banks_apart cent d r pd (f.trans g.symm)).symm
    exact drop.mono (on_bank_piece cent d r i s) (on_bank_piece cent d r l t)
  cases flag
  · exact shoulder i yes.2
  exact shoulder l yes.2

theorem masked_program {ρ:Type*}{N:ℕ}(D P Q:Rect)(cent:ρ→Site)(d r h k:ℕ)(x y:Site)
    (T:Atom ρ N→Prop):
    readProgram D P Q cent d r h k x y T ↔
      readProgram D P Q cent d r h k x y (fun v=>canRead D cent d r h v ∧ T v):=by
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
    · exact Or.inl ⟨s,t,u,v,⟨ad.1,u,v⟩,bit⟩
    right
    constructor
    · rcases a with out|⟨s,t,u,v,bit⟩
      · exact Or.inl out
      exact Or.inr ⟨s,t,u,v,⟨ad.1,u⟩,bit⟩
    rcases b with out|⟨s,t,u,v,bit⟩
    · exact Or.inl out
    exact Or.inr ⟨s,t,u,v,⟨ad.1,u⟩,bit⟩
  rwa [ite_eq_right f]

def lineLike (P:Rect):Prop:=P.xhi≤P.xlo ∨ P.yhi≤P.ylo
theorem line_meet (P Q:Rect)(hl:lineLike P):lineLike (meetRects P Q):=by
  rcases hl with h|h
  · exact Or.inl ((min_le_left ..).trans (h.trans (le_max_left ..)))
  exact Or.inr ((min_le_left ..).trans (h.trans (le_max_left ..)))
theorem source_atoms_flat {ρ:Type*}{N:ℕ}(D:Rect)(c:ρ→Site)(d r:ℕ)(v:Atom ρ N):
    lineLike (atomPorts D c d r v).1 ∧ lineLike (atomPorts D c d r v).2:=by
  have bankFlat (i:Port ρ N)(s:Side):lineLike (bankPiece c d r i s):=by
    apply line_meet
    rcases s with ⟨axis,b⟩
    cases axis <;> cases b <;> simp [lineLike,wallSegment]
  have sideFlat (s:Side):lineLike (boardSide D s):=by
    rcases s with ⟨axis,b⟩
    cases axis <;> cases b <;> simp [lineLike,boardSide]
  obtain ⟨e,mode,s,t⟩:=v
  rcases mode with _|flag
  · exact ⟨bankFlat _ _,bankFlat _ _⟩
  cases flag <;> exact ⟨bankFlat _ _,sideFlat _⟩

#print axioms eligible_atoms_disjoint
#print axioms source_atoms_flat
#print axioms masked_program
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
