import KiwiLean.R412.StarSources

/-!
# R412: the first block argument for forbidden points

If a route exits the initial star by its assigned link, we can
compare directly to the auxiliary vertex at the far end of that
link. This also covers a forbidden point one hop away: the other
remote link pins its score to the gate. Otherwise we need only
one separator, an outgoing link of the initial star itself.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan

variable {X B L E : Type*} [Fintype L] [DecidableEq L] {A : Atlas X B L}
  (P : StarPlan A E) (s : E → X → ℝ)

def Quiet (x z : X) (p : Route L) (r : ℝ) :=
  ∀ t ∈ P.word x z p, |s t.1 t.2.1 - s t.1 t.2.2| ≤ r

def NearGate (x : X) (l : L) (r : ℝ) :=
  ∀ f, P.incident x f → f ≠ P.long l → |s f x - s f (A.gate l)| ≤ r

def Exit (x : X) (g : E) (r : ℝ) :=
  ∃ l, A.graph.src l = A.tag x ∧
    ((g ≠ P.long l ∧ P.NearGate s x l r) ∨ P.Quiet s x (A.head l) (.single l) r)

variable {P s} {x y : X} {g : E} {r : ℝ}

theorem side_self (P : StarPlan A E) (s : E → X → ℝ) (l : L) (x : X)
    (hr : 0 ≤ r) {t : E × X × X} (h : t ∈ P.side l x x) :
    |s t.1 t.2.1 - s t.1 t.2.2| ≤ r := by
  obtain ⟨_,hu,hv⟩ := P.mem_block.mp h
  rw [hu,hv,sub_self,abs_zero]
  exact hr

theorem exit_of_start (hs : ∀ e z, s e (P.project e z) = s e z) (hr : 0 ≤ r)
    {l : L} (hl : A.graph.src l = A.tag x)
    (h : ∀ t ∈ P.side l x (A.gate l), |s t.1 t.2.1 - s t.1 t.2.2| ≤ r)
    (hg : g = P.long l → |s g x - s g (A.head l)| ≤ r) :
    P.Exit s x g r := by
  refine ⟨l,hl,?_⟩
  by_cases he : g = P.long l
  · right
    intro t ht
    simp only [word,hop,List.mem_append,List.mem_singleton] at ht
    rcases ht with (h'|rfl)|h'
    · exact h t h'
    · subst g
      simpa only [leg,hs] using hg rfl
    · exact P.side_self s _ _ hr h'
  left
  refine ⟨he,fun f hf hne => ?_⟩
  have h' := h _ ((P.split_incident hl hf).resolve_right hne)
  simpa only [leg,hs] using h'

theorem initial_route (hs : ∀ e z, s e (P.project e z) = s e z) (hr : 0 ≤ r)
    (hg : P.incident x g)
    (hgate : ∀ l f, A.graph.src l = A.graph.src f →
      s (P.long l) (A.gate l) = s (P.long l) (A.gate f))
    (hf : P.incident y g → ∃ l, A.graph.src l = A.tag y ∧ g ≠ P.long l ∧
      ∀ e, P.incident y e → e ≠ P.long l → s e y = s e (A.gate l))
    {p : Route L} (hp : A.path x y p) (h : P.Quiet s x y p r) :
    P.Exit s x g r := by
  cases p with
  | stay =>
    have he : A.tag x = A.tag y := hp
    have ht (f : E) : P.incident x f ↔ P.incident y f := by rw [incident,incident,he]
    · obtain ⟨l,hl,hne,hc⟩ := hf ((ht g).mp hg)
      refine ⟨l,hl.trans he.symm,.inl ⟨hne,fun f h' h'' => ?_⟩⟩
      have hh := h (P.leg f x y) (P.mem_block.mpr ⟨h',rfl,rfl⟩)
      simpa only [leg,hs,hc f ((ht f).mp h') h''] using hh
  | single l =>
    refine exit_of_start hs hr hp.1 (fun t ht => h t ?_) (fun he => ?_)
    · exact List.mem_append_left _ (List.mem_append_left _ ht)
    subst g
    have hi : P.incident y (P.long l) :=
      .inr ⟨A.rev l,mem_filter.mpr ⟨mem_univ _,(A.src_rev l).trans hp.2⟩,P.reverse l⟩
    obtain ⟨f,hl,hne,hc⟩ := hf hi
    have hg := hgate (A.rev l) f (((A.src_rev l).trans hp.2).trans hl.symm)
    rw [P.reverse] at hg
    have hh := h (P.leg (P.long l) x y)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    simpa only [leg,hs,hc _ hi hne,Atlas.head,hg] using hh
  | many l w f =>
    refine exit_of_start hs hr hp.1 (fun t ht => h t ?_) (fun he => ?_)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht))
    subst g
    have hh := h (P.leg (P.long l) x (A.head l))
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton_self _))))
    simpa only [leg,hs] using hh

end KiwiLean.R412.StarPlan
