import KiwiLean.WordTrees.Wave53_1Trace

namespace KiwiLean.Wave53_1
variable {A X : Type*} {w : List Bool}

structure ValidPartition (A : Type*) (w : List Bool) (τ : A → A) where
  rel : Setoid (Ports A w)
  anchors : ∀ i j, rel.r (i,0) (j,0) → i=j
  endpoints : ∀ i, rel.r (i,Fin.last w.length) (τ i,0)
  deterministic : ∀ e f, edgeLetter e=edgeLetter f → rel.r (inPort e) (inPort f) →
    rel.r (outPort e) (outPort f)

abbrev ValidPartition.Blocks {τ : A → A} (p : ValidPartition A w τ) := Quotient p.rel

def ValidPartition.block {τ : A → A} (p : ValidPartition A w τ) (i : Ports A w) :
    p.Blocks := Quotient.mk p.rel i

def ValidPartition.anchor {τ : A → A} (p : ValidPartition A w τ) : A ↪ p.Blocks :=
  ⟨fun i => p.block (i,0),fun _ _ h => p.anchors _ _ (Quotient.exact h)⟩

def ValidPartition.key {τ : A → A} (p : ValidPartition A w τ) (e : Steps A w) :
    Bool × p.Blocks := (edgeLetter e,p.block (inPort e))

def ValidPartition.target {τ : A → A} (p : ValidPartition A w τ) (e : Steps A w) :
    p.Blocks := p.block (outPort e)

theorem ValidPartition.key_consistent {τ : A → A} (p : ValidPartition A w τ) :
    ∀ e f, p.key e=p.key f → p.target e=p.target f := by
  intro e f h
  exact Quotient.sound (p.deterministic _ _ (congrArg Prod.fst h)
    (Quotient.exact (congrArg Prod.snd h)))

def tracePartition (a : A ↪ X) (τ : A → A) (B : Automaton X) (w : List Bool)
    (h : ∀ i,follow B w (a i)=a (τ i)) : ValidPartition A w τ where
  rel := Setoid.ker (trace a B w)
  anchors := by
    intro i j hx
    apply a.injective
    change trace a B w (i,0)=trace a B w (j,0) at hx
    simpa only [trace_start] using hx
  endpoints := by
    intro i
    change trace a B w (i,Fin.last w.length)=trace a B w (τ i,0)
    rw [trace_last,trace_start,h]
  deterministic := by
    intro e f hLetter hSrc
    change trace a B w (outPort e)=trace a B w (outPort f)
    change trace a B w (inPort e)=trace a B w (inPort f) at hSrc
    rw [←trace_step a B e,←trace_step a B f,hLetter,hSrc]

def traceBlocks (a : A ↪ X) (τ : A → A) (B : Automaton X) (w : List Bool)
    (h : ∀ i,follow B w (a i)=a (τ i)) : (tracePartition a τ B w h).Blocks ↪ X :=
  ⟨Quotient.lift (trace a B w) (fun _ _ hEq => hEq),by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro s t eq
    exact Quotient.sound eq⟩

theorem traceBlocks_anchor (a : A ↪ X) (τ : A → A) (B : Automaton X) (w : List Bool)
    (h : ∀ i,follow B w (a i)=a (τ i)) (i : A) :
    traceBlocks a τ B w h ((tracePartition a τ B w h).anchor i)=a i := trace_start a B w i

theorem realize_partition_trace (a : A ↪ X) {τ : A → A} (B : Automaton X)
    (p : ValidPartition A w τ) (e : p.Blocks ↪ X)
    (hA : ∀ i,e (p.anchor i)=a i)
    (ht : ∀ s,B (edgeLetter s) (e (p.block (inPort s)))=e (p.target s)) :
    (∀ i,follow B w (a i)=a (τ i)) ∧
      ∀ s t, p.rel.r s t ↔ trace a B w s=trace a B w t := by
  have he := (transition_equiv_trace a τ B w (e ∘ p.block) hA (fun i => by
    change e (p.block (i,Fin.last w.length))=a (τ i)
    rw [show p.block (i,Fin.last w.length)=p.anchor (τ i) from Quotient.sound (p.endpoints i),hA])).mp ht
  refine ⟨he.2,?_⟩
  intro s t
  have hs := congrFun he.1 s
  have ht' := congrFun he.1 t
  change e (p.block s)=_ at hs
  change e (p.block t)=_ at ht'
  rw [←hs,←ht']
  exact ⟨fun h => congrArg e (Quotient.sound h),fun h => Quotient.exact (e.injective h)⟩


theorem partition_ext {τ : A → A} {p q : ValidPartition A w τ}
    (h : ∀ x y, p.rel.r x y ↔ q.rel.r x y) : p=q := by
  have he : p.rel=q.rel := Setoid.ext h
  cases p with
  | mk p pa pe pd =>
    cases q with
    | mk q qa qe qd =>
      change p=q at he
      subst q
      rfl

abbrev PartitionLabel {τ : A → A} (a : A ↪ X) (p : ValidPartition A w τ) :=
  {e : p.Blocks ↪ X // ∀ i, e (p.anchor i)=a i}

abbrev Completion {τ : A → A} (p : ValidPartition A w τ) (e : p.Blocks ↪ X) :=
  {B : Automaton X // ∀ j, B (edgeLetter j) (e (p.block (inPort j)))=e (p.target j)}

abbrev PartitionPackages (a : A ↪ X) (τ : A → A) (w : List Bool) :=
  Σ p : ValidPartition A w τ, Σ e : PartitionLabel a p, Completion p e.val

theorem realization_endpoints (a : A ↪ X) (τ : A → A)
    (u : PartitionPackages a τ w) : ∀ i, follow u.2.2.val w (a i)=a (τ i) :=
  (realize_partition_trace a _ _ _ u.2.1.property u.2.2.property).1

def tracePackage (a : A ↪ X) (τ : A → A) (w : List Bool)
    (B : {B : Automaton X // ∀ i, follow B w (a i)=a (τ i)}) :
    PartitionPackages a τ w :=
  ⟨tracePartition a τ B.val w B.property,
    ⟨traceBlocks a τ B.val w B.property, traceBlocks_anchor a τ B.val w B.property⟩,
    ⟨B.val,trace_step a B.val⟩⟩

theorem package_ext {a : A ↪ X} {τ : A → A} {p q : ValidPartition A w τ}
    (hp : p=q) (e : PartitionLabel a p) (e' : PartitionLabel a q) (B : Completion p e.val)
    (B' : Completion q e'.val) (hb : B.val=B'.val)
    (h : ∀ t, e.val (p.block t)=e'.val (q.block t)) :
    (⟨p,e,B⟩ : PartitionPackages a τ w)=⟨q,e',B'⟩ := by
  subst q
  have ce : e=e' := by
    apply Subtype.ext
    ext u
    induction u using Quotient.inductionOn with
    | h v => exact h v
  subst e'
  exact congrArg (fun b : Completion p e.val => (⟨p,e,b⟩ : PartitionPackages a τ w))
    (Subtype.ext hb)

theorem tracePackage_eq (a : A ↪ X) (τ : A → A)
    (u : PartitionPackages a τ w) :
    tracePackage a τ w ⟨u.2.2.val,realization_endpoints a τ u⟩=u := by
  obtain ⟨p,⟨e,hE⟩,⟨B,hB⟩⟩ := u
  have hr := realize_partition_trace a B p e hE hB
  let h : ∀ i, follow B w (a i)=a (τ i) := hr.1
  change tracePackage a τ w ⟨B,h⟩=(⟨p,⟨e,hE⟩,⟨B,hB⟩⟩ : PartitionPackages a τ w)
  have hp : p=tracePartition a τ B w h := partition_ext hr.2
  apply package_ext hp.symm _ _ _ _ rfl
  intro t
  exact (congrFun (trace_unique a B w (e ∘ p.block) hE hB) t).symm

def endpointPartitionEquiv (a : A ↪ X) (τ : A → A) (w : List Bool) :
    {B : Automaton X // ∀ i, follow B w (a i)=a (τ i)} ≃ PartitionPackages a τ w where
  toFun := tracePackage a τ w
  invFun u := ⟨u.2.2.val,realization_endpoints a τ u⟩
  left_inv := fun _ => rfl
  right_inv := tracePackage_eq a τ

#print axioms endpointPartitionEquiv
end KiwiLean.Wave53_1
