module

public import KiwiLean.SpeyerP2bcSupport.P2bSenderReceiverIndices

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer KiwiLean.Speyer.Structure.Cells Matroid Set
open scoped Classical Topology BigOperators

variable {E : Type} [Fintype E]

def SenderReceiverLink (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (x : SenderActive M hm hn) (r : ReceiverActive M hm hn) : Prop :=
  let H := senderReceiverFlat M x.val.1
  let D := receiverDataFor M hn H
  ∃ j : D.Cell, r.val=⟨H,j,senderReceiverLabel M hn x.val.1⟩ ∧
    (D.model hm).model j=senderLiftedModel M hm hn x.val

theorem senderReceiverLink_existsUnique (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (x : SenderActive M hm hn) :
    ∃! r, SenderReceiverLink M hm hn x r := by
  obtain ⟨j,hj,hx⟩ := senderReceiver_forward_exists M hm hn x
  let H := senderReceiverFlat M x.val.1
  let D := receiverDataFor M hn H
  let r : ReceiverActive M hm hn := ⟨⟨H,j,senderReceiverLabel M hn x.val.1⟩,hj⟩
  refine ⟨r,⟨j,rfl,hx⟩,fun s hs=>?_⟩
  obtain ⟨k,hk,h'⟩ := hs
  have e : k=j := by
    apply zeroCell_index_injective D.N D.C D.all
    rw [←(D.model hm).polytope k,←(D.model hm).polytope j,h',hx]
  exact Subtype.ext (hk.trans (e ▸ rfl))

theorem receiver_senderLink_from_owner (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (r : ReceiverActive M hm hn)
    (x : SenderOwner M)
    (he : r.val.1=senderReceiverFlat M x)
    (hx : x.1.val=(Subtype.val '' r.val.2.2.val : Set E)) :
    ∃ s : SenderActive M hm hn, s.val.1=x ∧ SenderReceiverLink M hm hn s r := by
  rcases r with ⟨⟨H,j,F⟩,hr⟩
  change H=senderReceiverFlat M x at he
  subst H
  let H := senderReceiverFlat M x
  let D := receiverDataFor M hn H
  have hF : F=senderReceiverLabel M hn x := by
    apply Subtype.ext
    change F.val=Subtype.val ⁻¹' x.1.val
    change x.1.val=Subtype.val '' F.val at hx
    rw [hx,preimage_image_eq _ Subtype.val_injective]
  subst F
  let F := senderReceiverLabel M hn x
  have fne : F.val.Nonempty := senderReceiver_cut_nonempty
    (senderReceiver_fullLoss' M x.1.property.2.1.subset x.2) x.1.property.1
  have ha := hr.2.1
  obtain ⟨i,hi,_⟩ := sender_recovers_from_appendable D.N D.C D.cut D.ground D.all
    (D.model hm) F fne (D.nonemptyCut hm) D.nonloop j ha
  let P := senderPackageFor M hm hn x
  change (D.model hm).model j=senderLiftMatroid D.N (P.model i) (P.ground i) D.ground at hi
  have hRc := receiverMarkedAppendable_clean_contraction D.N D.C D.cut D.ground D.all
    (D.model hm) j F ha
  have wt := sender_lift_weight D.N D.ground (P.model i) (P.ground i) (P.clean i) hRc
    (hi ▸ (D.model hm).clean j)
  rw [←hi] at wt
  have pn : Cells.rankTop (P.model i)≠0 := (mul_ne_zero_iff.mp (wt ▸ hr.1)).1
  exact ⟨⟨⟨x,i⟩,pn⟩,rfl,j,rfl,hi⟩

theorem receiver_senderLink_exists (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (r : ReceiverActive M hm hn) :
    ∃ x, SenderReceiverLink M hm hn x r := by
  let H := r.val.1
  let D := receiverDataFor M hn H
  let X : Set E := Subtype.val '' r.val.2.2.val
  have hX : PositiveRayGroup M X := receiverBack_positive_group M hm D r.val.2.1
    r.property.1 r.val.2.2 r.property.2.1 r.property.2.2
  obtain ⟨q,hq,_⟩ := fullLoss_receiver_idx M D.good (show FullLoss M (M.E \ H.val) H.val X from r.val.2.2.property)
  let x : SenderOwner M := ⟨⟨X,hX⟩,q⟩
  obtain ⟨s,_,hs⟩ := receiver_senderLink_from_owner M hm hn r x (Subtype.ext hq.symm) rfl
  exact ⟨s,hs⟩

def receiverSourceGround (M : Matroid E) (hn : ∀ i∈M.E,M.IsNonloop i) (r : ReceiverRaw M hn) :
    Set E := Subtype.val '' r.2.2.val

theorem senderReceiverLabel_image (M : Matroid E) (hn : ∀ i∈M.E,M.IsNonloop i) (s : SenderOwner M) :
    (Subtype.val '' (senderReceiverLabel M hn s).val : Set E)=s.1.val := by
  have K := senderReceiver_fullLoss' M s.1.property.2.1.subset s.2
  change Subtype.val '' (Subtype.val ⁻¹' s.1.val : Set (senderReceiverGround M s.1.val s.2))=_
  exact image_preimage_eq_of_subset (by simpa using K.1)

theorem senderReceiverLink_injective (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) {a b : SenderActive M hm hn} {r : ReceiverActive M hm hn}
    (ha : SenderReceiverLink M hm hn a r) (hb : SenderReceiverLink M hm hn b r) : a=b := by
  obtain ⟨j,haj,ha⟩ := ha
  obtain ⟨k,hbk,hb⟩ := hb
  have eq := haj.symm.trans hbk
  have eH := congrArg (fun (r : ReceiverRaw M hn)=>r.1.val) eq
  have eX := congrArg (receiverSourceGround M hn) eq
  change (Subtype.val '' (senderReceiverLabel M hn a.val.1).val : Set E)=
    Subtype.val '' (senderReceiverLabel M hn b.val.1).val at eX
  rw [senderReceiverLabel_image,senderReceiverLabel_image] at eX
  rcases a with ⟨⟨⟨⟨X,hX⟩,q⟩,i⟩,ha'⟩
  rcases b with ⟨⟨⟨⟨Y,hY⟩,p⟩,l⟩,hb'⟩
  change X=Y at eX
  subst Y
  have K := senderReceiver_fullLoss' M hX.2.1.subset q
  obtain ⟨w,_,hw⟩ := fullLoss_receiver_idx M (senderReceiver_good M hX q) K
  change senderReceiverGround M X q=senderReceiverGround M X p at eH
  have e : p=q := (hw p eH.symm).trans (hw q rfl).symm
  subst p
  have ej : j=k := by
    have H := (Sigma.mk.inj_iff.mp eq).2
    exact congrArg Sigma.fst (eq_of_heq H)
  subst k
  let D := senderReceiverData M hn hX q
  let P := senderPackage M hm hn hX q
  have hL : senderLiftMatroid D.N (P.model i) (P.ground i) D.ground =
      senderLiftMatroid D.N (P.model l) (P.ground l) D.ground := ha.symm.trans hb
  have model := sender_model_eq_of_same_lift D.N D.ground _ _ (P.ground i) (P.ground l) hL
  have il : i=l := by
    apply zeroCell_index_injective
    rw [←P.polytope i,←P.polytope l,model]
  subst l
  rfl

noncomputable def senderReceiverEquiv (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) :
    SenderActive M hm hn ≃ ReceiverActive M hm hn := by
  let f (x : SenderActive M hm hn) := Classical.choose (senderReceiverLink_existsUnique M hm hn x)
  have link (x : SenderActive M hm hn) : SenderReceiverLink M hm hn x (f x) :=
    (Classical.choose_spec (senderReceiverLink_existsUnique M hm hn x)).1
  apply Equiv.ofBijective f
  refine ⟨fun x y h=>senderReceiverLink_injective M hm hn (link x) (h.symm ▸ link y),fun r=>?_⟩
  obtain ⟨x,hx⟩ := receiver_senderLink_exists M hm hn r
  exact ⟨x,((Classical.choose_spec (senderReceiverLink_existsUnique M hm hn x)).2 r hx).symm⟩

theorem senderReceiverEquiv_link (M : Matroid E) (hm : CircuitConnected M)
    (hn : ∀ i∈M.E,M.IsNonloop i) (x : SenderActive M hm hn) :
    SenderReceiverLink M hm hn x (senderReceiverEquiv M hm hn x) :=
  (Classical.choose_spec (senderReceiverLink_existsUnique M hm hn x)).1

#print axioms receiver_senderLink_exists
#print axioms senderReceiverEquiv_link
end KiwiLean.Speyer.Structure.Penultimate
