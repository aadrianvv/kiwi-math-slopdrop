import KiwiLean.P25b.DecodeLinks

/-! R408 §7. Decode a priority gap match by reading an ordered
selection of leaves. At a binary join both active children must be
rigid. With one active child the gap product enters the transfer.
The stronger induction statement also permits a skipped prefix. -/
namespace KiwiLean.P25b.Decode
open Normalize
set_option autoImplicit false

variable {N D : ℕ} {A Q : Type*} {C : ℕ → Type*} (B : Alphabet A C)

inductive Read : Diagram N D A Q → List Q → {n : ℕ} → C n → Prop
  | one {p t a q c} (value : B.atom a = some c) :
      Read (.leaf p ((t,a),some q)) [q] c
  | single {p a x y w n} {c : C n} (b : Bool) (child : Read (side b x y) w c) :
      Read (.fork p a x y) w (B.edge a.1.2 b n c)
  | both {p a x y w v n m} {c : C n} {d : C m}
      (rigid : ∀ b, B.elastic a.1.2 b = false)
      (left : Read x w c) (right : Read y v d) :
      Read (.fork p a x y) (w ++ v) ((B.node a.1.2).join n m c d)

variable {B} {x y : Diagram N D A Q} {r : Q → Q → Prop}
    {p : ℕ} {a : Mark N D A Q}

theorem Proper.parts (h : Proper B (.fork p a x y)) (b : Bool) :
    Link B a.1.1 a.1.2 b (side b x y) ∧ Proper B (side b x y) := by
  cases h with
  | fork links kids => exact ⟨links b,kids b⟩

private theorem together {v w s t : List Q} (h : List.Forall₂ r v w) (g : List.Forall₂ r s t) :
    List.Forall₂ r (v++s) (w++t) := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h ih

def Lift (B : Alphabet A C) (r : Q → Q → Prop) (x y : Diagram N D A Q) : Prop :=
  Proper B x → Proper B y → ∀ {w n} {c : C n}, Read B x w c →
    ∃ v g, List.Forall₂ r w v ∧ Jump B.edge y (tag x) g ∧ Read B y v (g n c)

theorem Lift.down {s t : Diagram N D A Q} {b : Bool} (le : x.priority ≤ p)
    (ih : Lift B r x (side b s t)) : Lift B r x (.fork p a s t) := by
  intro l m w n c read
  obtain ⟨v,g,rel,jump,sub⟩ := ih l (m.parts b).2 read
  exact ⟨v,B.edge a.1.2 b * g,rel,.down b (l.legal.prio.ge.trans le) jump,
    .single b sub⟩

theorem Lift.rigid {t : Tag N D} {key : A} {b : Bool}
    (l : Link B t key b x) (m : Link B t key b y)
    (px : Proper B x) (py : Proper B y) (ih : Lift B r x y)
    (h : B.elastic key b = false) {w n} {c : C n} (rd : Read B x w c) :
    ∃ v, List.Forall₂ r w v ∧ Read B y v c := by
  obtain ⟨v,g,rel,jump,sub⟩ := ih px py rd
  rw [l.rigid m jump py h] at sub
  exact ⟨v,rel,sub⟩

theorem decode (gap : Plan.Gap (same r) x y) : Lift B r x y := by
  induction gap with
  | @left x p a s t le _ ih => exact Lift.down (b := true) le ih
  | @right x p a s t le _ ih => exact Lift.down (b := false) le ih
  | @leaf p a b eq =>
    intro _ _ w n c read
    cases read with
    | @one _ t key q u value =>
      rcases b with ⟨b,_|q'⟩
      · exact False.elim eq.2
      have e : (t,key) = b := eq.1
      subst b
      exact ⟨[q'],1,.cons eq.2 .nil,.here,.one value⟩
  | @fork p a b s t u v eq _ _ left right =>
    rcases a with ⟨a,ma⟩
    rcases b with ⟨b,mb⟩
    have e : a = b := eq.1
    subst b
    intro l m w n c read
    cases read with
    | @both _ _ _ _ _ _ _ _ _ _ h first second =>
      obtain ⟨l₁,p₁⟩ := l.parts true
      obtain ⟨m₁,q₁⟩ := m.parts true
      obtain ⟨l₂,p₂⟩ := l.parts false
      obtain ⟨m₂,q₂⟩ := m.parts false
      obtain ⟨w₁,r₁,d₁⟩ := left.rigid l₁ m₁ p₁ q₁ (h true) first
      obtain ⟨w₂,r₂,d₂⟩ := right.rigid l₂ m₂ p₂ q₂ (h false) second
      exact ⟨_,1,together r₁ r₂,.here,.both h d₁ d₂⟩
    | @single _ _ _ _ _ i ci dir child =>
      obtain ⟨ll,pl⟩ := l.parts dir
      obtain ⟨mm,pm⟩ := m.parts dir
      have ih : Lift B r (side dir s t) (side dir u v) := by
        cases dir
        · exact right
        exact left
      obtain ⟨w',g,rel,jump,sub⟩ := ih pl pm child
      have same := ll.preserve mm jump pm
      refine ⟨w',1,rel,.here,?_⟩
      change Read B _ w' (B.edge a.2 dir n ci)
      rw [← show B.edge a.2 dir * g = B.edge a.2 dir from same]
      exact .single dir sub


/-- At the root no rigid depth can be lost. -/
theorem root (gap : Plan.Gap (same r) x y) (l : Proper B x) (m : Proper B y)
    (head : (tag x).head = false) (depth : (tag x).depth.val = 0)
    {w n} {c : C n} (read : Read B x w c) :
    ∃ v, List.Forall₂ r w v ∧ Read B y v c := by
  obtain ⟨v,g,rel,jump,sub⟩ := decode gap l m read
  have high : N ≤ (tag x).priority := by simp [Tag.priority,head]
  rcases jump.depth m.legal high with lt|ok
  · omega
  rw [ok.2] at sub
  exact ⟨v,rel,sub⟩

/-- A comparable pair of selections with the same full colour and
increasing labels in leaf order. The colour alphabet varies with the
length, including lengths larger than any fixed cutoff. -/
theorem select_pair [Finite A] [IsPreorder Q r] (h : WellQuasiOrdered r)
    (f : ℕ → Diagram N D A Q) (valid : ∀ i, Proper B (f i))
    (head : ∀ i, (tag (f i)).head = false) (depth : ∀ i, (tag (f i)).depth.val = 0) :
    ∃ i j, i < j ∧ ∀ {w n} {c : C n}, Read B (f i) w c →
      ∃ v, List.Forall₂ r w v ∧ Read B (f j) v c := by
  obtain ⟨i,j,lt,gap⟩ := comparable h f (fun i => (valid i).legal.bound)
  exact ⟨i,j,lt,fun rd => root gap (valid i) (valid j) (head i) (depth i) rd⟩

#print axioms select_pair
end KiwiLean.P25b.Decode
