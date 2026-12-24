import KiwiLean.P25b.MinimalBad

/-! R408 §7. Ordered binary trees with priorities. Skipping a node
requires its priority to be at least that of the source subtree. Both
children have prescribed positions, so no unbounded list argument is
needed. Unary operations can use an empty leaf in the unused position. -/

namespace KiwiLean.P25b
set_option autoImplicit false

inductive Plan (α : Type*) where
| leaf (p : ℕ) (a : α)
| fork (p : ℕ) (a : α) (left right : Plan α)

namespace Plan
variable {α : Type*} {r : α → α → Prop} {x y z : Plan α} {i j : ℕ}

def priority : Plan α → ℕ
  | leaf p _ => p
  | fork p _ _ _ => p

def nodes : Plan α → ℕ
  | leaf _ _ => 1
  | fork _ _ s t => nodes s + nodes t + 1

inductive Gap (r : α → α → Prop) : Plan α → Plan α → Prop where
| leaf {p a b} : r a b → Gap r (.leaf p a) (.leaf p b)
| fork {p a b s t u v} : r a b → Gap r s u → Gap r t v →
    Gap r (.fork p a s t) (.fork p b u v)
| left {x p a s t} : x.priority ≤ p → Gap r x s → Gap r x (.fork p a s t)
| right {x p a s t} : x.priority ≤ p → Gap r x t → Gap r x (.fork p a s t)

theorem Gap.priority_le (a : Gap r x y) : x.priority ≤ y.priority := by
  cases a <;> first | exact le_rfl | assumption

theorem Gap.trans [IsTrans α r] (a : Gap r x y) (b : Gap r y z) : Gap r x z := by
  induction z generalizing x y with
  | leaf =>
    cases b with
    | leaf h =>
      cases a with
      | leaf e => exact .leaf (trans_of r e h)
  | fork p q u v iu iv =>
    cases b with
    | left h e => exact .left (a.priority_le.trans h) (iu a e)
    | right h e => exact .right (a.priority_le.trans h) (iv a e)
    | fork h l d =>
      cases a with
      | left k e => exact .left k (iu e l)
      | right k e => exact .right k (iv e d)
      | fork k f g => exact .fork (trans_of r k h) (iu f l) (iv g d)

theorem Gap.refl [Std.Refl r] (x : Plan α) : Gap r x x := by
  induction x with
  | leaf => exact .leaf (refl_of r _)
  | fork _ _ _ _ l d => exact .fork (refl_of r _) l d

instance [IsPreorder α r] : IsPreorder (Plan α) (Gap r) where
  refl := Gap.refl
  trans _ _ _ := Gap.trans

/-- All branches use priorities in [i,j), stopping upon reaching T. -/
inductive Stage (T : Set (Plan α)) (i j : ℕ) : Plan α → Prop where
| stop {x : Plan α} : x ∈ T → Stage T i j x
| step {p a s t} : i ≤ p → p < j → Stage T i j s → Stage T i j t →
    Stage T i j (.fork p a s t)

def branches (T : Set (Plan α)) (j : ℕ) : Set (Plan α) :=
  {x | ∃ p < j, ∃ a s t, s ∈ T ∧ t ∈ T ∧ x = .fork p a s t}

variable [IsPreorder α r] {T : Set (Plan α)}

theorem branches_good (h : WellQuasiOrdered r) (ht : Good (Gap r) T) (j : ℕ) :
    Good (Gap r) (branches T j) := by
  intro f hf
  choose p hp a s t hs ht' eq using hf
  let c (n : ℕ) : Fin j := ⟨p n,hp n⟩
  obtain ⟨e,he⟩ := (Finite.wellQuasiOrdered (α := Fin j) Eq).exists_monotone_subseq c
  obtain ⟨d,hd⟩ := h.exists_monotone_subseq (a ∘ e)
  obtain ⟨b,hb⟩ := ht.subseq (s ∘ e ∘ d) (fun _ => hs _)
  obtain ⟨k,l,lt,right⟩ := ht (t ∘ e ∘ d ∘ b) (fun _ => ht' _)
  have bd := b.strictMono lt
  have dd := d.strictMono bd
  have pp := congrArg Fin.val (he _ _ dd.le)
  refine ⟨_,_,e.strictMono dd,?_⟩
  change p _ = p _ at pp
  rw [eq,eq (e (d (b l))),pp]
  exact .fork (hd _ _ bd.le) (hb _ _ lt.le) right

/-- At the first branch of priority i, stop and use the whole tree
rooted there as a label. Such branches below a host root are proper
predecessors of that host under the gap rule. -/
private theorem raise_level {P : Set (Plan α)} (hx : Stage T i j x)
    (test : ∀ u, Stage T i j u → priority u = i → Gap r u x → nodes u ≤ nodes x → u ∈ P) :
    Stage (T ∪ P) (i+1) j x := by
  induction hx with
  | stop a => exact .stop (.inl a)
  | @step p a s t lo hi l d il id =>
    rcases lo.eq_or_lt with rfl|lower
    · exact .stop (.inr (test _ (.step le_rfl hi l d) rfl (Gap.refl _) le_rfl))
    apply Stage.step lower hi
    · apply il
      intro u hu pu gu nu
      exact test _ hu pu (.left (pu ▸ lo) gu) (by simp only [nodes]; omega)
    · apply id
      intro u hu pu gu nu
      exact test _ hu pu (.right (pu ▸ lo) gu) (by simp only [nodes]; omega)

theorem stage_good {i j : ℕ} {T : Set (Plan α)} (h : WellQuasiOrdered r) (ht : Good (Gap r) T) :
    Good (Gap r) {x | Stage T i j x} := by
  by_cases room : i < j
  · by_contra no
    obtain ⟨f,bf,small⟩ := minimal_bad nodes no
    let P := {x | Stage T i j x ∧ ∃ n, Gap r x (f n) ∧ nodes x < nodes (f n)}
    have base := ht.union (show Good (Gap r) P from small)
    have next : Good (Gap r) {x | Stage (T ∪ P) (i+1) j x} := stage_good h base
    have front := ht.union (branches_good h next j)
    suffices ∀ n, f n ∈ T ∪ branches {x | Stage (T ∪ P) (i+1) j x} j by
      obtain ⟨k,l,kl,e⟩ := front f this
      exact bf.2 _ _ kl e
    intro n
    have fn := bf.1 n
    change Stage T i j (f n) at fn
    generalize eq : f n = z at fn ⊢
    cases fn with
    | stop v => exact .inl v
    | @step p a s t lo hi l d =>
      right
      refine ⟨p,hi,a,s,t,raise_level (r := r) l ?_,raise_level (r := r) d ?_,rfl⟩
      · intro u hu pu gu nu
        refine ⟨hu,n,?_⟩
        rw [eq]
        exact ⟨.left (pu ▸ lo) gu,by simp only [nodes]; omega⟩
      · intro u hu pu gu nu
        refine ⟨hu,n,?_⟩
        rw [eq]
        exact ⟨.right (pu ▸ lo) gu,by simp only [nodes]; omega⟩
  apply ht.mono
  intro x hx
  cases hx with
  | stop v => exact v
  | step => omega
termination_by j - i
decreasing_by omega

def Bounded (j : ℕ) : Plan α → Prop
  | leaf p _ => p < j
  | fork p _ s t => p < j ∧ s.Bounded j ∧ t.Bounded j

/-- Finite-priority version of the binary plane tree theorem.
A gap above the root is subject to the same rule as an internal gap. -/
theorem gap_wqo (h : WellQuasiOrdered r) (j : ℕ) :
    Good (Gap r) {x | Bounded j x} := by
  let L : Set (Plan α) := {x | ∃ p < j, ∃ a, x = .leaf p a}
  have leaves : Good (Gap r) L := by
    intro f hf
    choose p hp a eq using hf
    let c (n : ℕ) : Fin j := ⟨p n,hp n⟩
    obtain ⟨e,he⟩ := (Finite.wellQuasiOrdered (α := Fin j) Eq).exists_monotone_subseq c
    obtain ⟨k,l,lt,right⟩ := h (a ∘ e)
    have pp : p (e k) = p (e l) := congrArg Fin.val (he _ _ lt.le)
    refine ⟨_,_,e.strictMono lt,?_⟩
    rw [eq,eq (e l),pp]
    exact .leaf right
  apply (stage_good (i := 0) (j := j) h leaves).mono
  intro x hx
  change x.Bounded j at hx
  change Stage L 0 j x
  induction x with
  | leaf p a => exact .stop ⟨p,hx,a,rfl⟩
  | fork p a s t l d =>
    exact .step (Nat.zero_le p) hx.1 (l hx.2.1) (d hx.2.2)

end Plan

#print axioms Plan.Gap.trans
#print axioms Plan.stage_good
#print axioms Plan.gap_wqo
end KiwiLean.P25b
