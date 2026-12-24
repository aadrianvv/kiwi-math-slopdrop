import KiwiLean.P25a.JointOrbits

/-! The finite residual of a closed permutation group. We intersect its closed
normal subgroups of finite index. Each is open, but this fact is unnecessary
for the argument. All oligomorphy assertions concern the indicated part. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α ι τ β : Type*} {G H K : GroupOn α} {X : Set α}

def orbit (G : GroupOn α) (X : Set α) (ι : Type*) : Setoid (ι → X) where
  r := Moves G
  iseqv := by
    constructor
    · exact fun _ => ⟨1,G.one_mem,fun _ => rfl⟩
    · rintro x y ⟨g,hg,e⟩
      exact ⟨g⁻¹,G.inv_mem hg,fun i => by rw [← e i]; simp⟩
    · rintro x y z ⟨g,hg,e⟩ ⟨f,hf,d⟩
      exact ⟨f*g,G.mul_mem hf hg,fun i => (congrArg f (e i)).trans (d i)⟩

def Oligo (G : GroupOn α) (X : Set α) := JointFinite {G} X

theorem finite_of_code (r : Setoid τ) [Finite β] (f : τ → β)
    (hf : ∀ x y, f x = f y → r.r x y) : Finite (Quotient r) := by
  apply Finite.of_injective (fun q : Quotient r => f q.out)
  intro x y he
  simpa only [Quotient.out_eq] using
    (show Quotient.mk r x.out = Quotient.mk r y.out from Quotient.sound (hf _ _ he))

theorem Oligo.iff : Oligo G X ↔ ∀ n : ℕ, Finite (Quotient (orbit G X (Fin n))) := by
  have eq (n : ℕ) : orbit G X (Fin n) = joint {G} X (Fin n) := by
    apply Setoid.ext
    intro x y
    change Moves G x y ↔ ∀ H ∈ ({G} : Set (GroupOn α)), Moves H x y
    simp
  simp only [Oligo,JointFinite,eq]

theorem Oligo.finite (h : Oligo G X) (ι : Type*) [Finite ι] :
    Finite (Quotient (orbit G X ι)) := by
  let : Finite (Quotient (joint {G} X ι)) := JointFinite.arbitrary h _
  exact finite_of_code _ (Quotient.mk (joint {G} X ι))
    (fun _ _ he => Quotient.exact he G (Set.mem_singleton _))

def Closed (G : GroupOn α) := finiteAgreementClosure G = G

theorem Closed.inf (h : Closed G) (k : Closed K) : Closed (G ⊓ K) := by
  apply le_antisymm _ (le_finiteAgreementClosure _)
  intro g hg
  constructor
  · rw [← h]
    intro S
    obtain ⟨f,hf,e⟩ := hg S
    exact ⟨f,hf.1,e⟩
  · rw [← k]
    intro S
    obtain ⟨f,hf,e⟩ := hg S
    exact ⟨f,hf.2,e⟩

def NormalIn (H G : GroupOn α) : Prop :=
  ∀ g ∈ G, ∀ h ∈ H, g*h*g⁻¹ ∈ H

def FewCosets (H G : GroupOn α) : Prop :=
  ∃ n : ℕ, ∃ c : G → Fin n, ∀ g h : G, c g = c h → g.val * h.val⁻¹ ∈ H

theorem few_of_code [Finite β] (c : G → β)
    (hc : ∀ g h : G, c g = c h → g.val * h.val⁻¹ ∈ H) : FewCosets H G :=
  ⟨_,(Finite.equivFin β) ∘ c,fun g h he => hc g h ((Finite.equivFin β).injective he)⟩

structure Stage (G H : GroupOn α) : Prop where
  sub : H ≤ G
  closed : Closed H
  normal : NormalIn H G
  few : FewCosets H G

def residual (G : GroupOn α) : GroupOn α := sInf { H | Stage G H }

theorem Stage.self (h : Closed G) : Stage G G :=
  ⟨le_rfl,h,fun _ hg _ hh => G.mul_mem (G.mul_mem hg hh) (G.inv_mem hg),
    few_of_code (fun _ => ()) (fun g f _ => G.mul_mem g.property (G.inv_mem f.property))⟩

theorem Stage.inf (h : Stage G H) (k : Stage G K) : Stage G (H ⊓ K) := by
  obtain ⟨_,c,hc⟩ := h.few
  obtain ⟨_,d,hd⟩ := k.few
  exact ⟨inf_le_left.trans h.sub,h.closed.inf k.closed,
    fun g hg f hf => ⟨h.normal g hg f hf.1,k.normal g hg f hf.2⟩,
    few_of_code (fun g => (c g,d g)) (fun g f he =>
      ⟨hc g f (congrArg Prod.fst he),hd g f (congrArg Prod.snd he)⟩)⟩

theorem Stage.restrict (h : Stage G H) (k : K ≤ G) (cl : Closed K) :
    Stage K (K ⊓ H) := by
  obtain ⟨_,c,hc⟩ := h.few
  exact ⟨inf_le_left,cl.inf h.closed,fun g hg f hf =>
    ⟨K.mul_mem (K.mul_mem hg hf.1) (K.inv_mem hg),h.normal g (k hg) f hf.2⟩,
    few_of_code (fun g : K => c ⟨g,k g.property⟩) (fun g f he =>
      ⟨K.mul_mem g.property (K.inv_mem f.property),hc _ _ he⟩)⟩

theorem residual_le (h : Closed G) : residual G ≤ G :=
  sInf_le (show G ∈ {H | Stage G H} from Stage.self h)

theorem residual_mono (h : Closed K) (sub : K ≤ G) : residual K ≤ residual G := by
  intro g hg
  rw [residual,Subgroup.mem_sInf]
  intro H hH
  exact (Subgroup.mem_sInf.mp hg _ (Stage.restrict hH sub h)).2

theorem Stage.oligo (h : Stage G H) (o : Oligo G X) : Oligo H X := by
  apply Oligo.iff.mpr
  intro n
  let Q := Quotient (orbit G X (Fin n))
  let : Finite Q := o.finite _
  let q := Quotient.mk (orbit G X (Fin n))
  have lift (x : Fin n → X) : ∃ g : G, ∀ i, g.val ((q x).out i) = (x i).val := by
    obtain ⟨g,hg,e⟩ := (show Moves G (q x).out x from Quotient.mk_out (s := orbit G X (Fin n)) x)
    exact ⟨⟨g,hg⟩,e⟩
  choose g e using lift
  obtain ⟨_,c,hc⟩ := h.few
  apply finite_of_code _ (fun x => (q x,c (g x)))
  intro x y he
  obtain ⟨eq,eq'⟩ := Prod.mk.inj he
  refine ⟨_,hc _ _ eq'.symm,?_⟩
  intro i
  rw [Equiv.Perm.mul_apply,← e x i]
  simp [eq,e]

def Invariant (G : GroupOn α) (X : Set α) (r : Setoid (ι → X)) : Prop :=
  ∀ x y u v, Moves G (Sum.elim x y) (Sum.elim u v) → (r.r x y ↔ r.r u v)

theorem NormalIn.invariant (h : NormalIn H G) (X : Set α) (ι : Type*) :
    Invariant G X (orbit H X ι) := by
  have move (x y u v : ι → X) (m : Moves G (Sum.elim x y) (Sum.elim u v))
      (k : Moves H x y) : Moves H u v := by
    obtain ⟨g,hg,e⟩ := m
    obtain ⟨f,hf,d⟩ := k
    refine ⟨_,h g hg f hf,?_⟩
    intro i
    have hu : g (x i) = (u i).val := e (Sum.inl i)
    have hv : g (y i) = (v i).val := e (Sum.inr i)
    rw [← hu]
    simp [d,hv]
  exact fun x y u v m =>
    ⟨move x y u v m,move u v x y ((orbit G X _).symm m)⟩

theorem Oligo.invariants (o : Oligo G X) (ι : Type*) [Finite ι] :
    Finite {r : Setoid (ι → X) // Invariant G X r} := by
  let Q := Quotient (orbit G X (ι ⊕ ι))
  let : Finite Q := o.finite _
  let f (r : {r : Setoid (ι → X) // Invariant G X r}) (q : Q) :=
    r.val.r (q.out ∘ Sum.inl) (q.out ∘ Sum.inr)
  apply Finite.of_injective f
  intro r t e
  apply Subtype.ext
  apply Setoid.ext
  intro x y
  let q : Q := Quotient.mk _ (Sum.elim x y)
  have m : Moves G (Sum.elim (q.out ∘ Sum.inl) (q.out ∘ Sum.inr)) (Sum.elim x y) := by
    have he : Sum.elim (q.out ∘ Sum.inl) (q.out ∘ Sum.inr) = q.out := by
      funext i
      cases i <;> rfl
    rw [he]
    exact Quotient.mk_out (s := orbit G X (ι ⊕ ι)) (Sum.elim x y)
  exact (r.property _ _ _ _ m).symm.trans
    ((Iff.of_eq (congrFun e q)).trans (t.property _ _ _ _ m))

theorem Oligo.stages (o : Oligo G X) : JointFinite {H | Stage G H} X := by
  intro n
  let P := {r : Setoid (Fin n → X) // Invariant G X r ∧ Finite (Quotient r)}
  let : Finite {r : Setoid (Fin n → X) // Invariant G X r} := o.invariants _
  let : Finite P := Finite.of_injective
    (fun p : P => (⟨p.val,p.property.1⟩ : {r : Setoid (Fin n → X) // Invariant G X r}))
    (fun _ _ h => Subtype.ext (congrArg (fun t : {r : Setoid (Fin n → X) // Invariant G X r} => t.val) h))
  let (p : P) : Finite (Quotient p.val) := p.property.2
  apply finite_of_code _ (fun x => fun p : P => Quotient.mk p.val x)
  intro x y e H hH
  let p : P := ⟨orbit H X (Fin n),Stage.normal hH |>.invariant _ _,
    (Stage.oligo hH o).finite _⟩
  exact Quotient.exact (congrFun e p)

/-- The finite residual still has finitely many orbits in every arity. -/
theorem Oligo.residual [Countable α] (o : Oligo G X) (cl : Closed G)
    (out : ∀ g ∈ G, ∀ a ∉ X, g a = a) : Oligo (residual G) X := by
  have h : Approximation {H | Stage G H} X := by
    refine ⟨⟨G,Stage.self cl⟩,fun H hH K hK =>
      ⟨H ⊓ K,Stage.inf hH hK,inf_le_left,inf_le_right⟩,
      fun _ h => Stage.closed h,?_,?_,o.stages⟩
    · intro H hH g hg a ha
      by_contra hn
      have e := g.injective (out g (Stage.sub hH hg) (g a) hn)
      exact hn (e.symm ▸ ha)
    · exact fun T hT => ⟨G,Stage.self cl,fun g hg a ha => out g hg a (hT a ha)⟩
  apply Oligo.iff.mpr
  intro n
  let : Finite (Quotient (joint {H | Stage G H} X (Fin n))) := o.stages _
  apply finite_of_code _ (Quotient.mk (joint {H | Stage G H} X (Fin n)))
  intro x y e
  obtain ⟨g,hg,_,d⟩ := h.realize (Quotient.exact e)
  exact ⟨g,Subgroup.mem_sInf.mpr hg,d⟩

#print axioms Oligo.residual
#print axioms residual_mono
end KiwiLean.P25a
