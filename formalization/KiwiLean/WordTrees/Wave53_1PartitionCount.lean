import KiwiLean.WordTrees.Wave53_1Partitions

namespace KiwiLean.Wave53_1
open scoped BigOperators
variable {A X : Type*} {w : List Bool} {τ : A → A}

instance [Finite A] : Finite (ValidPartition A w τ) :=
  Finite.of_injective (fun p => p.rel.r) (fun p q h => partition_ext (fun x y => by
    change p.rel.r=q.rel.r at h
    rw [h]))

noncomputable def completionEquiv (p : ValidPartition A w τ) (e : p.Blocks ↪ X) :
    Completion p e ≃
      {f : Bool × X → X // ∀ j, f (edgeLetter j,e (p.block (inPort j)))=e (p.target j)} where
  toFun B := ⟨fun k => B.val k.1 k.2,B.property⟩
  invFun f := ⟨fun b x => f.val (b,x),f.property⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro f
    apply Subtype.ext
    funext k
    cases k
    rfl

def relabelKey (e : Q ↪ X) : Bool × Q ↪ Bool × X :=
  ⟨fun k => (k.1,e k.2),fun a b h => by
    change (a.1,e a.2)=(b.1,e b.2) at h
    exact Prod.ext (congrArg (Prod.fst : Bool × X → Bool) h)
      (e.injective (congrArg (Prod.snd : Bool × X → X) h))⟩

theorem completion_card [Fintype X] [Finite A] (p : ValidPartition A w τ) (e : p.Blocks ↪ X) :
    Nat.card (Completion p e)=(Fintype.card X)^(2*Fintype.card X-Nat.card (Set.range p.key)) := by
  classical
  let src := (relabelKey e) ∘ p.key
  have he (j : Steps A w) : src j=(edgeLetter j,e (p.block (inPort j))) := rfl
  have hc : ∀ i j, src i=src j → e (p.target i)=e (p.target j) := by
    intro i j eq
    exact congrArg e (p.key_consistent _ _ ((relabelKey e).injective eq))
  let _ : Fintype (Completion p e) := Fintype.ofFinite _
  let _ : Fintype {f : Bool × X → X // ∀ j, f (src j)=e (p.target j)} := Fintype.ofFinite _
  let _ : Fintype (Set.range p.key) := Fintype.ofFinite _
  let _ : Fintype (Set.range src) := Fintype.ofFinite _
  have eqCount := forced_card src (fun j => e (p.target j)) hc
  have er : Set.range p.key ≃ Set.range src := by
    exact Equiv.ofBijective
      (fun k => ⟨relabelKey e k.val,by obtain ⟨i,hi⟩ := k.property; exact ⟨i,congrArg (relabelKey e) hi⟩⟩)
      ⟨fun a b equal => Subtype.ext ((relabelKey e).injective (congrArg Subtype.val equal)),
        fun k => by
          obtain ⟨i,hi⟩ := k.property
          exact ⟨⟨p.key i,⟨i,rfl⟩⟩,Subtype.ext hi⟩⟩
  have hC : Nat.card (Completion p e) =
      Nat.card {f : Bool × X → X // ∀ j, f (src j)=e (p.target j)} :=
    Nat.card_congr (completionEquiv p e)
  rw [hC]
  have hF : Nat.card {f : Bool × X → X // ∀ j, f (src j)=e (p.target j)} =
      (Fintype.card X)^(Fintype.card (Bool × X)-Nat.card (Set.range src)) := by
    simpa only [Nat.card_eq_fintype_card] using eqCount
  rw [hF,Fintype.card_prod,Fintype.card_bool,←Nat.card_congr er]

theorem partition_label_card [Fintype A] [Fintype X] (a : A ↪ X)
    (p : ValidPartition A w τ) :
    Nat.card (PartitionLabel a p) =
      (Fintype.card X-Fintype.card A).descFactorial (Nat.card p.Blocks-Fintype.card A) := by
  classical
  let _ : Fintype p.Blocks := Fintype.ofFinite _
  let _ : Fintype (PartitionLabel a p) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using extendEmbedding_card p.anchor a

/-- The exact finite equality-partition evaluation of anchored word equations.
Terms with too many blocks automatically vanish by the descending factorial. -/
theorem anchored_partition_sum [Fintype A] [Fintype X] (a : A ↪ X) (τ : A → A)
    (w : List Bool) :
    letI := Fintype.ofFinite (ValidPartition A w τ)
    Nat.card {B : Automaton X // ∀ i, follow B w (a i)=a (τ i)} =
      ∑ p : ValidPartition A w τ,
        (Fintype.card X-Fintype.card A).descFactorial (Nat.card p.Blocks-Fintype.card A) *
          (Fintype.card X)^(2*Fintype.card X-Nat.card (Set.range p.key)) := by
  classical
  let _ : Fintype (ValidPartition A w τ) := Fintype.ofFinite _
  let _ (p : ValidPartition A w τ) : Fintype (PartitionLabel a p) := Fintype.ofFinite _
  let _ (p : ValidPartition A w τ) (e : PartitionLabel a p) :
      Fintype (Completion p e.val) := Fintype.ofFinite _
  rw [Nat.card_congr (endpointPartitionEquiv a τ w),Nat.card_eq_fintype_card]
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.card_sigma]
  have hc (e : PartitionLabel a p) :
      Fintype.card (Completion p e.val) =
        (Fintype.card X)^(2*Fintype.card X-Nat.card (Set.range p.key)) := by
    rw [←Nat.card_eq_fintype_card]
    exact completion_card p e.val
  simp only [hc,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Nat.cast_id]
  rw [←Nat.card_eq_fintype_card,partition_label_card]

#print axioms anchored_partition_sum
end KiwiLean.Wave53_1
