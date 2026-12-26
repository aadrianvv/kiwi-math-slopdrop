import KiwiLean.R404.Dec26OrdinaryLegAtoms
import KiwiLean.R404.Dec26TrueTransverseSwitch
import KiwiLean.R404.Dec26SharpPortStability
/-! An actual chart leg has at most 48 ordinary (all-white) positive
segment-to-segment reads. The room for ALL those prices is the ONE
ordinary clipped rectangle. No positive price on a special paint or
on a punctured board appears. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def clippedBank {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r h:ℕ)(i:Port ρ N):Set Site:=
  bank cent d r i ∩ keepSide D (vertexCenter cent d r i) (h+2)
def interiorGate {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r h:ℕ)(i:Port ρ N):Prop:=
  boxAround (vertexCenter cent d r i) (h+2)⊆D.sites

theorem on_board_pieces {ρ:Type*}{N:ℕ}(D:Rect)(cent:ρ→Site)(d r h:ℕ)
    (i:Port ρ N){z:Site}(mem:z∈D.sites):
    z∈clippedBank D cent d r h i ↔ ∃s:Side,interiorGate D cent d r h i ∧ z∈(bankPiece cent d r i s).sites:=by
  by_cases cap:interiorGate D cent d r h i
  · have yes:boxAround (vertexCenter cent d r i) (h+2)⊆D.sites:=cap
    simpa only [clippedBank,keepSide,ite_eq_left yes,inter_univ,cap,true_and] using bank_is_four cent d r i z
  have no:¬boxAround (vertexCenter cent d r i) (h+2)⊆D.sites:=cap
  simp only [clippedBank,keepSide,ite_eq_right no,mem_inter_iff,mem_compl_iff,mem,not_true_eq_false,
    and_false,cap,false_and,exists_false]

theorem outside_incidence {ρ:Type*}{N:ℕ}(V D:Rect)(cent:ρ→Site)(d r h:ℕ)(i:Port ρ N):
    (clippedBank D cent d r h i∩(V.sites\D.sites)).Nonempty ↔
      (bank cent d r i∩(V.sites\D.sites)).Nonempty:=by
  constructor
  · rintro ⟨z,⟨ba,_⟩,vz⟩;exact ⟨z,ba,vz⟩
  rintro ⟨z,ba,vz⟩
  refine ⟨z,⟨ba,?_⟩,vz⟩
  unfold keepSide
  split
  · trivial
  exact vz.2

-- Each existential ranges over FOUR × FOUR sides, not over micro-sites.
def direct16 {ρ:Type*}{N:ℕ}(V D:Rect)(cent:ρ→Site)(d r h:ℕ)(i j:Port ρ N)(ω:Config):Prop:=
  ∃s t:Side,interiorGate D cent d r h i ∧ interiorGate D cent d r h j ∧
    SingleMove.linkRead (meetRects V D) (bankPiece cent d r i s) (bankPiece cent d r j t) true ω
def exposed16 {ρ:Type*}{N:ℕ}(V D:Rect)(cent:ρ→Site)(d r h:ℕ)(i:Port ρ N)(ω:Config):Prop:=
  ∃s t:Side,interiorGate D cent d r h i ∧ openSide V D t ∧
    SingleMove.linkRead (meetRects V D) (bankPiece cent d r i s) (boardSide D t) true ω
def outsideBit {ρ:Type*}{N:ℕ}(V D:Rect)(cent:ρ→Site)(d r:ℕ)(i:Port ρ N):Prop:=
  (bank cent d r i∩(V.sites\D.sites)).Nonempty

theorem clear_leg_fortyeight {ρ:Type*}{N:ℕ}(V D P Q:Rect)(cent:ρ→Site)(d r h k:ℕ)
    (i j:Port ρ N)(ω:Config)(small:V.smallFor D)(clear:clearRoom V D P Q k):
    across (panelSites V D P Q k ω) (clippedBank D cent d r h i) (clippedBank D cent d r h j) ↔
      direct16 V D cent d r h i j ω ∨ ((outsideBit V D cent d r i ∨ exposed16 V D cent d r h i ω) ∧
      (outsideBit V D cent d r j ∨ exposed16 V D cent d r h j ω)):=by
  let W:=(V.sites∩D.sites)∩openSites ω
  let A:Port ρ N→Set Site:=clippedBank D cent d r h
  have sub:W⊆D.sites:=fun _ x=>x.1.2
  have face (p q:Rect):across W p.sites q.sites ↔ SingleMove.linkRead (meetRects V D) p q true ω:=by
    simp only [SingleMove.linkRead,meetRects_sites]
    rfl
  have direct:across W (A i) (A j) ↔ direct16 V D cent d r h i j ω:=by
    rw [read_union_bank sub (fun s:Side=>(bankPiece cent d r i s).sites)
      (fun t:Side=>(bankPiece cent d r j t).sites) (fun _=>interiorGate D cent d r h i)
      (fun _=>interiorGate D cent d r h j)
      (fun _ m=>on_board_pieces D cent d r h i m) (fun _ m=>on_board_pieces D cent d r h j m)]
    simp only [direct16,face]
  have shoulder (i:Port ρ N):across W (A i) (exposed V D) ↔ exposed16 V D cent d r h i ω:=by
    rw [read_union_bank sub (fun s:Side=>(bankPiece cent d r i s).sites)
      (fun t:Side=>(boardSide D t).sites) (fun _=>interiorGate D cent d r h i) (openSide V D)
      (fun _ m=>on_board_pieces D cent d r h i m) (fun _ m=>shoulder_four V D m)]
    simp only [exposed16,face]
  have original:=ordinary_price_of_clear V D P Q k ω (A i) (A j) small clear
  change _ ↔ across W (A i) (A j) ∨ _ at original
  rw [direct,shoulder,shoulder] at original
  simpa only [A,outside_incidence,outsideBit] using original

theorem blocked_leg_deterministic {ρ:Type*}{N:ℕ}(V D P Q:Rect)(cent:ρ→Site)(d r h k:ℕ)
    (i j:Port ρ N)(ω:Config)(small:V.smallFor D)(blocked:¬clearRoom V D P Q k):
    across (panelSites V D P Q k ω) (clippedBank D cent d r h i) (clippedBank D cent d r h j) ↔
      outsideBit V D cent d r i ∧ outsideBit V D cent d r j:=by
  rw [panelSites,ite_eq_right blocked]
  constructor
  · rintro ⟨a,ma,b,mb,path⟩
    exact ⟨⟨a,ma.1,path.1⟩,⟨b,mb.1,path.target_mem⟩⟩
  rintro ⟨a,b⟩
  obtain ⟨u,uin,uo⟩:=(outside_incidence V D cent d r h i).mpr a
  obtain ⟨v,vin,vo⟩:=(outside_incidence V D cent d r h j).mpr b
  exact ⟨u,uin,v,vin,exterior_connected V D small u uo v vo⟩

#print axioms clear_leg_fortyeight
#print axioms blocked_leg_deterministic
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
