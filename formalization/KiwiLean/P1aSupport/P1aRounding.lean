module

public import KiwiLean.P1aSupport.P1aMatchingDecode
public import KiwiLean.P1aSupport.P1aBridge

@[expose] public section

namespace KiwiLean.P1a
open scoped BigOperators

def slotCell {P : Type*} {d t : ℕ} : MatchSlot P d t → P
  | .inl y => y.1
  | .inr y => y.1

def cellSlots {P : Type*} {d t : ℕ} (l : P) :
    Fin d ⊕ Fin t ≃ {s : MatchSlot P d t // slotCell s=l} where
  toFun := fun s => match s with
    | .inl i => ⟨.inl (l,i),rfl⟩
    | .inr j => ⟨.inr (l,j),rfl⟩
  invFun := fun s => match s.val with
    | .inl y => .inl y.2
    | .inr y => .inr y.2
  left_inv := by rintro (i|j) <;> rfl
  right_inv := by rintro ⟨⟨m,i⟩|⟨m,j⟩,h⟩ <;> change m=l at h <;> subst m <;> rfl

theorem routed_point_support {X P C : Type*} [DecidableEq P] [DecidableEq C] {d t : ℕ}
    (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ)
    (hw : ∀ l x,0≤w l x) (hg : ∀ l x,0≤g l x)
    (f : MatchLeft X P C → MatchRight P C d t)
    (hp : ∀ a,0<matchingGadget color w g W a (f a)) (x : X) (s : MatchSlot P d t)
    (h : routed f x s) : 0<w (slotCell s) x+g (slotCell s) x := by
  rcases s with ⟨l,j⟩|⟨l,j⟩
  · obtain ⟨i,hi,_⟩ := h
    have H := hp (.inl x); rw [hi] at H
    change 0<(if color x=i then w l x else 0) at H
    change 0<w l x+g l x
    have := hg l x
    split at H <;> linarith
  · have H := hp (.inl x)
    change f (.inl x)=.inr (.inr (l,j)) at h
    rw [h] at H
    change 0<g l x/t at H
    change 0<w l x+g l x
    have hp' : 0<g l x := (div_pos_iff.mp H).elim And.left (fun h => False.elim ((not_lt_of_ge (hg l x)) h.1))
    have := hw l x
    linarith

theorem routed_witness_color {X P C : Type*} [DecidableEq P] [DecidableEq C] {d t : ℕ}
    (color : X→C) (w g : P → X → ℝ) (W : P → C → ℝ)
    (f : MatchLeft X P C → MatchRight P C d t)
    (hp : ∀ a,0<matchingGadget color w g W a (f a))
    (x : X) (l : P) (j : Fin d) (h : routed f x (.inl (l,j))) :
    f (.inl x) = .inl (l,color x) := by
  obtain ⟨i,hi,_⟩ := h
  have H := hp (.inl x); rw [hi] at H
  have hc : color x=i := by by_contra hn; simp [matchingGadget,hn] at H
  rw [hc]
  exact hi

theorem round_support_allocation
    {V P C : Type*} [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]
    {X : Finset V} (col : V → C) (d k : ℕ) (hd : 0<d) (hdk : d≤k)
    (mass w g : P → Point X → ℝ)
    (hSplit : ∀ l x,0≤w l x ∧ 0≤g l x ∧ w l x+g l x=mass l x)
    (hPoints : ∀ x,∑ l,(w l x+g l x)=1)
    (hColors : ∀ l i,colorMass (fun x : Point X => col x.val) (w l) i≤1)
    (hCells : ∀ l,(∑ x,w l x)=(d:ℝ) ∧ (∑ x,g l x)=(k:ℝ)-(d:ℝ)) :
    ∃ assign : Point X → P, (∀ x,0<mass (assign x) x) ∧
      ∀ l,(assignedCell assign l).card=k ∧ d≤((assignedCell assign l).image col).card := by
  classical
  let c (x : Point X) := col x.val
  let W (l : P) := colorMass c (w l)
  have hw (l : P) (x : Point X) := (hSplit l x).1
  have hg (l : P) (x : Point X) := (hSplit l x).2.1
  have hW (l : P) (i : C) : W l i=∑ x, if c x=i then w l x else 0 := by
    simp only [W,colorMass,Finset.sum_filter]
  have hb (l : P) (i : C) : 0≤W l i ∧ W l i≤1 :=
    ⟨Finset.sum_nonneg fun x _ => hw l x,hColors l i⟩
  have hwd (l : P) : (∑ i,W l i)=(d:ℝ) := (colored_sum c (w l)).trans (hCells l).1
  have ht (l : P) : (∑ x,g l x)=((k-d : ℕ):ℝ) := by rw [Nat.cast_sub hdk]; exact (hCells l).2
  obtain ⟨f,hf,hp⟩ := matchingGadget_bijection c w g W hd hw hg hb hW hwd hPoints ht
  obtain ⟨e,he⟩ := routed_equiv c w g W f hf hp
  let a (x : Point X) : P := slotCell (e x)
  refine ⟨a,?_,?_⟩
  · intro x
    rw [←(hSplit _ x).2.2]
    exact routed_point_support c w g W hw hg f hp x (e x) (he x)
  · intro l
    let B := {x : Point X // a x=l}
    let cell : B ≃ ↥(assignedCell a l) :=
      { toFun := fun x => ⟨x.val.val,(assignedCell_member a l x.val.val).mpr ⟨_,rfl,x.property⟩⟩
        invFun := fun y => ⟨Classical.choose ((assignedCell_member a l y.val).mp y.property),
          (Classical.choose_spec ((assignedCell_member a l y.val).mp y.property)).2⟩
        left_inv := by
          intro x
          apply Subtype.ext; apply Subtype.ext
          exact (Classical.choose_spec ((assignedCell_member a l x.val.val).mp
            ((assignedCell_member a l x.val.val).mpr ⟨x.val,rfl,x.property⟩))).1
        right_inv := by
          intro y
          apply Subtype.ext
          exact (Classical.choose_spec ((assignedCell_member a l y.val).mp y.property)).1 }
    let slots : B ≃ {s : MatchSlot P d (k-d) // slotCell s=l} :=
      { toFun := fun x => ⟨e x.val,x.property⟩
        invFun := fun y => ⟨e.symm y.val,by simp [a,y.property]⟩
        left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply _
        right_inv := by intro x; apply Subtype.ext; exact e.apply_symm_apply _ }
    have hcard := Fintype.card_congr (((cellSlots (d := d) (t := k-d) l).trans slots.symm).trans cell)
    refine ⟨?_,?_⟩
    · simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at hcard
      omega
    · let F (i : Fin d) := e.symm (.inl (l,i))
      have hF (i : Fin d) : e (F i)=.inl (l,i) := e.apply_symm_apply _
      have hcol (i : Fin d) : f (.inl (F i))=.inl (l,c (F i)) := by
        have h := he (F i)
        rw [hF] at h
        exact routed_witness_color c w g W f hp (F i) l i h
      let gcol (i : Fin d) : ↥((assignedCell a l).image col) :=
        ⟨c (F i),Finset.mem_image.mpr ⟨(F i).val,
          (assignedCell_member a l (F i).val).mpr ⟨F i,rfl,by change slotCell (e (F i))=l; rw [hF]; rfl⟩,rfl⟩⟩
      have hinj : Function.Injective gcol := by
        intro i j h
        have hc : c (F i)=c (F j) := congrArg Subtype.val h
        have hs : f (.inl (F i))=f (.inl (F j)) := by rw [hcol i,hcol j,hc]
        have H := congrArg e (Sum.inl.inj (hf.injective hs))
        rw [hF,hF] at H
        exact congrArg Prod.snd (Sum.inl.inj H)
      simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective gcol hinj

theorem partition_from_limit
    {V P C : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]
    (X : Finset V) (col : V → C) (hGP : InGeneralPosition X)
    (d k : ℕ) (hd : 0 < d) (hdk : d≤k) (mass : P → Point X → ℝ)
    (hm : ∀ l x, 0 ≤ mass l x) (hPoint : ∀ x, ∑ l, mass l x = 1)
    (hCell : ∀ l, ∑ x, mass l x = k)
    (hCap : ∀ l, (d:ℝ) ≤ cappedMass (colorMass (fun x : Point X => col x.val) (mass l)))
    (hSep : ∀ l m : P, l ≠ m → ∃ (φ : V →ₗ[ℝ] ℝ) (c : ℝ), φ ≠ 0 ∧
      (∀ x, 0 < mass l x → c ≤ φ x.val) ∧ (∀ x, 0 < mass m x → φ x.val ≤ c)) :
    ∃ assign : Point X → P,
      (∀ l, (assignedCell assign l).card = k ∧ d ≤ ((assignedCell assign l).image col).card) ∧
      ∀ l m : P, l ≠ m →
        Disjoint (convexHull ℝ (assignedCell assign l : Set V))
          (convexHull ℝ (assignedCell assign m : Set V)) :=
  partition_from_limit_and_rounding X col hGP d k hd mass hm hPoint hCell hCap hSep
    (round_support_allocation col d k hd hdk mass)

#print axioms round_support_allocation
#print axioms partition_from_limit
end KiwiLean.P1a
