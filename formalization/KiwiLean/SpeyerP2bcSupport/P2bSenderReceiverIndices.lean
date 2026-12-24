module

public import KiwiLean.SpeyerP2bcSupport.P2bSenderPositivePart

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

abbrev SenderFlat (M : Matroid E) := {X : Set E // PositiveRayGroup M X}
abbrev SenderOwner (M : Matroid E) := Σ X : SenderFlat M, TerminalIdx (M ／ X.val)
abbrev ReceiverFlat (M : Matroid E) := {H : Set E // ReceiverGroundGood M H}

theorem receiverDataFor (M : Matroid E) (hn : ∀ i∈M.E,M.IsNonloop i) (H : ReceiverFlat M) :
    ReceiverData M H.val :=
  ⟨H.property,fun i hi=>hn i (H.property.2.1.subset hi)⟩

noncomputable def senderPackageFor (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (s : SenderOwner M) :=
  senderPackage M hm hn s.1.property s.2

abbrev SenderCellOf (M : Matroid E) (_hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (s : SenderOwner M) :=
  let D := senderReceiverData M hn s.1.property s.2
  let F : Set (senderReceiverGround M s.1.val s.2) := Subtype.val ⁻¹' s.1.val
  let hf := senderReceiver_cut_mem M (senderReceiver_fullLoss' M s.1.property.2.1.subset s.2)
  ZeroCell (D.N.comap (Subtype.val : F→_)) (fun X=>D.C (Subtype.val '' X))
    (senderCut_full_ground D.N hf)

abbrev SenderRaw (M : Matroid E) (hm : CircuitConnected M) (hn : ∀ i∈M.E,M.IsNonloop i) :=
  Σ s : SenderOwner M, SenderCellOf M hm hn s

def senderActive (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (x : SenderRaw M hm hn) : Prop :=
  Cells.rankTop ((senderPackageFor M hm hn x.1).model x.2)≠0

abbrev SenderActive (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) := {x : SenderRaw M hm hn // senderActive M hm hn x}

abbrev ReceiverRaw (M : Matroid E) (hn : ∀ i∈M.E,M.IsNonloop i) :=
  Σ H : ReceiverFlat M, Σ _j : (receiverDataFor M hn H).Cell,
    {F : Set H.val // (receiverDataFor M hn H).C F}

def receiverActive (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (r : ReceiverRaw M hn) : Prop :=
  let D := receiverDataFor M hn r.1
  Cells.rankTop ((D.model hm).model r.2.1)≠0 ∧
    receiverMarkedAppendable D.N D.C D.cut D.all (D.model hm) r.2.1 r.2.2 ∧
    AllPositiveComponents (D.N ／ r.2.2.val)

abbrev ReceiverActive (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) := {r : ReceiverRaw M hn // receiverActive M hm hn r}

noncomputable def senderReceiverFlat (M : Matroid E) (s : SenderOwner M) : ReceiverFlat M :=
  ⟨senderReceiverGround M s.1.val s.2,senderReceiver_good M s.1.property s.2⟩

noncomputable def senderReceiverLabel (M : Matroid E) (hn : ∀ i∈M.E,M.IsNonloop i)
    (s : SenderOwner M) :
    {F : Set (senderReceiverFlat M s).val // (receiverDataFor M hn (senderReceiverFlat M s)).C F} :=
  ⟨Subtype.val ⁻¹' s.1.val,senderReceiver_cut_mem M (senderReceiver_fullLoss' M s.1.property.2.1.subset s.2)⟩

noncomputable def senderLiftedModel (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (x : SenderRaw M hm hn) :
    Matroid (Option (senderReceiverFlat M x.1).val) :=
  let D := receiverDataFor M hn (senderReceiverFlat M x.1)
  let P := senderPackageFor M hm hn x.1
  senderLiftMatroid D.N (P.model x.2) (P.ground x.2) D.ground

theorem senderReceiver_forward_exists (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (x : SenderActive M hm hn) :
    let H := senderReceiverFlat M x.val.1
    let D := receiverDataFor M hn H
    let F := senderReceiverLabel M hn x.val.1
    ∃ j : D.Cell, receiverActive M hm hn ⟨H,j,F⟩ ∧
      (D.model hm).model j=senderLiftedModel M hm hn x.val := by
  intro H D F
  rcases x with ⟨⟨⟨⟨X,hX⟩,q⟩,i⟩,hx⟩
  obtain ⟨j,happ,he,hw⟩ := senderPackage_forward M hm hn hX q i
  have K := senderReceiver_positive_term M hX q
  exact ⟨j,⟨fun h=>mul_ne_zero hx K.1 (hw.symm ▸ h),happ,K.2⟩,he⟩

#print axioms senderReceiver_forward_exists
end KiwiLean.Speyer.Structure.Penultimate
