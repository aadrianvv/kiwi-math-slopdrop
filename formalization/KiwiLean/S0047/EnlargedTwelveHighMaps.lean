import KiwiLean.S0047.EnlargedTwelveRowChain
import KiwiLean.S0047.EnlargedColumnPacketQuotient

/-! On every branch the LR witnesses yield actual surjective complex
intertwiners. The target of each map is the full tensor of the two
packet representations for the disjoint symmetric groups. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl ColumnLR CriticalHook Representation Shape ShortTail
open scoped TensorProduct Classical

def BlockQuotient (α β μ : YoungDiagram) : Prop :=
  ∃ h : μ.card = α.card+β.card,
    ∃ F : IntertwiningMap (sourceBlock (μ.toPartition h))
      (packetProduct (α.toPartition rfl) (β.toPartition rfl)), Function.Surjective F

theorem block_quotient {α β μ : YoungDiagram}
    (T : Nonempty (TauCeti.LRTableau α μ β)) : BlockQuotient α β μ := by
  let a := α.toPartition rfl
  let b := β.toPartition rfl
  let z := μ.toPartition (Classical.choice T).card_eq
  have LR : 0 < lrCount a b z := by
    unfold lrCount
    simp only [a,b,z,YoungDiagram.ofPartition_toPartition]
    exact Nat.card_pos_iff.mpr ⟨T,inferInstance⟩
  let : AddCommGroup (Specht (partitionTableau a) ⊗[ℂ] Specht (partitionTableau b)) :=
    Module.addCommMonoidToAddCommGroup ℂ
  let : (spechtRep (partitionTableau a)).IsIrreducible := specht_irreducible _
  let : (spechtRep (partitionTableau b)).IsIrreducible := specht_irreducible _
  let : (packetProduct a b).IsIrreducible := external_irreducible
    (V:=Specht (partitionTableau a)) (W:=Specht (partitionTableau b))
    (spechtRep (partitionTableau a)) (spechtRep (partitionTableau b))
  obtain ⟨F,H⟩ := true_packet_map a b z LR
  exact ⟨(Classical.choice T).card_eq,F,onto_irreducible F H⟩

def StripQuotients (α β : YoungDiagram) (ds : List ℕ) : Prop :=
  ∃ path : ℕ → YoungDiagram, path 0 = α ∧ path ds.length = β ∧
    ∀ i : Fin ds.length, BlockQuotient (path i.val) (rect 1 (ds.get i)) (path (i.val+1))

theorem strip_quotients {α β : YoungDiagram} {ds : List ℕ} (H : PieriChain α β ds) :
    StripQuotients α β ds := by
  obtain ⟨path,A,B,T⟩ := H
  exact ⟨path,A,B,fun i => block_quotient (T i)⟩

def MarkedMaps (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (d : ℕ) (ps : List (ℕ × ℕ)) (τ s e : YoungDiagram),
    d ≤ 4 ∧ (ps.map Prod.fst).sum = 23 ∧ (ps.map Prod.snd).sum = 2*r ∧
    (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ d ∧ (p.2 ≠ 0 → p.1 = d)) ∧ Clearance ps ∧
    Placed (ps.map (fun p => p.1+p.2)) s ∧ Placed (ps.map Prod.snd) e ∧
    s.card = 23+2*r ∧ e.card = 2*r ∧ (∀ i, Even (e.colLen i)) ∧ e.rowLen 0 ≤ 8 ∧
    τ.card = (staircase 10).card ∧ Cut.RegularCyclicShape 10 τ ∧ BlockQuotient τ s μ

def ColumnMaps (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (k : ℕ) (τ υ ν : YoungDiagram), 8 ≤ k ∧ k ≤ 10 ∧
    τ.card = (staircase k).card ∧ Cut.RegularCyclicShape k τ ∧ ArmTarget r υ ∧
    StripQuotients (hAdd τ υ) ν (Demand.palette 12 k r) ∧ BlockQuotient ν (rect 1 (r%2)) μ

def RowMaps (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ υ α β : YoungDiagram, ArmTarget r υ ∧
    StripQuotients (hAdd (rect 6 1) υ) α (Demand.marked 12 r) ∧
    StripQuotients α β (Demand.other 12) ∧ BlockQuotient β (rect 1 (r%2)) μ.transpose

theorem high_maps {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    MarkedMaps μ (armRadius n) ∨ ColumnMaps μ (armRadius n) ∨ RowMaps μ (armRadius n) := by
  obtain M|D|W := high_tableaux hn hm t H N high
  · obtain ⟨d,ps,τ,s,e,du,B,Q,F,A,S,E,ss,ee,ev,width,ts,reg,T⟩ := M
    exact Or.inl ⟨d,ps,τ,s,e,du,B,Q,F,A,S,E,ss,ee,ev,width,ts,reg,block_quotient T⟩
  · obtain ⟨k,τ,υ,ν,kl,ku,size,reg,arm,chain,last⟩ := D
    exact Or.inr (Or.inl ⟨k,τ,υ,ν,kl,ku,size,reg,arm,strip_quotients chain,block_quotient last⟩)
  · obtain ⟨υ,α,β,arm,A,B,last⟩ := W
    exact Or.inr (Or.inr ⟨υ,α,β,arm,strip_quotients A,strip_quotients B,block_quotient last⟩)

#print axioms block_quotient
#print axioms high_maps
end
end KiwiLean.S0047.TwelveResidual
