import KiwiLean.R412.UsedSubdiagram
import KiwiLean.R412.StubDiagram
import KiwiLean.R412.UsedDouble
import KiwiLean.R412.ThreePieces
import KiwiLean.R412.ThreePortHost
import KiwiLean.R412.UsedOrient
import KiwiLean.R412.SocketOrientation

/-!
# R412: refine precisely the named edges

A cut edge keeps its old name for the first half; the second
half and the new point have the same additional name. Cutting
commutes with incidence embeddings if the selection on the
target is the image of the original selection. A stub is
obtained by omitting the new halves.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Diagram

variable {V E Y W L : Type*} {H : Diagram V E} {K : Diagram W L}

def refineAt (H : Diagram V E) (p : E → Prop) :
    Diagram (V ⊕ {e // p e}) (E ⊕ {e // p e}) where
  src := Sum.elim (fun e => .inl (H.src e)) (fun e => .inr e)
  dst := Sum.elim (fun e => if h : p e then .inr ⟨e,h⟩ else .inl (H.dst e))
    (fun e => .inl (H.dst e.val))

def stubInto (H : Diagram V E) (D : Finset E) :
    (H.stub D).IncidenceEmbedding (H.refineAt (· ∈ D)) where
  vertex := Function.Embedding.refl _
  edge := ⟨Sum.inl,Sum.inl_injective⟩
  src _ := rfl
  dst e := by
    change (H.stub D).dst e = (H.refineAt (· ∈ D)).dst (.inl e)
    by_cases h : e∈D
    · rw [H.stub_leaf D h]
      simp [refineAt,h]
    · rw [H.stub_old D h]
      simp [refineAt,h]

namespace IncidenceEmbedding

variable (a : H.IncidenceEmbedding K) (p : E → Prop)

def cuts (j : L) := ∃ e, p e ∧ a.edge e = j

theorem cuts_iff (e : E) : a.cuts p (a.edge e) ↔ p e := by
  constructor
  · rintro ⟨f,hf,he⟩
    exact a.edge.injective he ▸ hf
  exact fun he => ⟨e,he,rfl⟩

def refinedEdge : {e // p e} ↪ {j // a.cuts p j} where
  toFun e := ⟨a.edge e.val,(a.cuts_iff p e.val).mpr e.property⟩
  inj' := by
    intro _ _ he
    exact Subtype.ext (a.edge.injective (congrArg (fun q : {j // a.cuts p j} => q.val) he))

def refined : (H.refineAt p).IncidenceEmbedding (K.refineAt (a.cuts p)) where
  vertex := Function.Embedding.sumMap a.vertex (a.refinedEdge p)
  edge := Function.Embedding.sumMap a.edge (a.refinedEdge p)
  src := by
    rintro (e|e)
    · exact congrArg Sum.inl (a.src e)
    rfl
  dst := by
    rintro (e|e)
    · change Sum.map a.vertex (a.refinedEdge p)
        (if h : p e then .inr ⟨e,h⟩ else .inl (H.dst e)) =
        if h : a.cuts p (a.edge e) then .inr ⟨a.edge e,h⟩ else .inl (K.dst (a.edge e))
      by_cases he : p e
      · rw [dite_eq_left he,dite_eq_left ((a.cuts_iff p _).mpr he)]
        rfl
      rw [dite_eq_right he,dite_eq_right (mt (a.cuts_iff p _).mp he)]
      exact congrArg Sum.inl (a.dst e)
    exact congrArg Sum.inl (a.dst e.val)

end IncidenceEmbedding

end Diagram
end KiwiLean.R412.Routing
end

/-!
## selective cuts inside an existing subdivision

First insert every midpoint using the uniform refinement.
Keep the original vertices and just the selected midpoints.
The path positions of a source gap are 2i, 2i+1, 2i+2,
so the filtered endpoints determine one or two new gaps.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Diagram

variable {V E Y W L : Type*} {H : Diagram V E} {K : Diagram W L}

namespace Split

variable (U : H.Split Y) (p : U.Gap → Prop)

def preserve : Y ⊕ U.Gap → Prop := Sum.elim (fun _ => True) p

def finer : H.Split {z // U.preserve p z} :=
  U.doubled.retain (U.preserve p) (fun _ => trivial)

def includePoint : Y ⊕ {j // p j} ↪ {z // U.preserve p z} where
  toFun := Sum.elim (fun y => ⟨.inl y,trivial⟩) (fun j => ⟨.inr j.val,j.property⟩)
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Sum.inl.inj (congrArg (fun q : {z // U.preserve p z} => q.val) h))
    · have h' : (Sum.inl a : Y ⊕ U.Gap) = .inr b.val :=
        congrArg (fun q : {z // U.preserve p z} => q.val) h
      cases h'
    · have h' : (Sum.inr a.val : Y ⊕ U.Gap) = .inl b :=
        congrArg (fun q : {z // U.preserve p z} => q.val) h
      cases h'
    exact congrArg Sum.inr (Subtype.ext
      (Sum.inr.inj (congrArg (fun q : {z // U.preserve p z} => q.val) h)))

def code : U.Gap ⊕ {j // p j} → U.Gap × Bool :=
  Sum.elim (fun j => (j,false)) (fun k => (k.val,true))

theorem code_one : Function.Injective (U.code p) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · exact (Bool.false_ne_true (congrArg Prod.snd h)).elim
  · exact ((by decide : true ≠ false) (congrArg Prod.snd h)).elim
  exact congrArg Sum.inr (Subtype.ext (congrArg Prod.fst h))

def address (b : U.Gap × Bool) :=
  (b.1.1,CutList.rank (fun z => decide (U.preserve p z)) (U.doubled.path b.1.1)
    (U.doubledGap b).2.val)

theorem in_range (b : U.Gap × Bool) :
    (U.doubledGap b).2.val < (U.doubled.path b.1.1).length := by
  have hh := (U.doubledGap b).2.isLt
  change _ < (U.doubled.inner b.1.1).length+1 at hh
  rw [U.doubled.path_length]
  omega

theorem retained (a : U.Gap ⊕ {j // p j}) :
    U.preserve p ((U.doubled.path (U.code p a).1.1)[(U.doubledGap (U.code p a)).2.val]'(U.in_range _)) := by
  rcases a with ⟨e,j⟩|⟨⟨e,j⟩,hp⟩
  · have hj : j.val < (U.path e).length := by rw [U.path_length]; have := j.isLt; omega
    change U.preserve p ((U.doubled.path e)[2*j.val]'(by rw [U.doubled.path_length,U.doubled_len]; have := j.isLt; omega))
    rw [U.doubled_at_even _ _ hj]
    trivial
  have hj : j.val ≤ (U.inner e).length := Nat.le_of_lt_succ j.isLt
  change U.preserve p ((U.doubled.path e)[2*j.val+1]'(by rw [U.doubled.path_length,U.doubled_len]; omega))
  rw [U.doubled_at_odd _ _ hj]
  exact hp

theorem address_one : Function.Injective (fun a => U.address p (U.code p a)) := by
  intro a b h
  apply U.code_one p
  apply U.doubledGap_inj
  have he : (U.doubledGap (U.code p a)).1 = (U.doubledGap (U.code p b)).1 :=
    congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  have ha := U.retained p a
  have hb := U.retained p b
  let q := fun z => decide (U.preserve p z)
  have aux (i j : U.doubled.Gap) (heq : i.1 = j.1)
      (hia : i.2.val < (U.doubled.path i.1).length) (hjb : j.2.val < (U.doubled.path j.1).length)
      (hi : U.preserve p ((U.doubled.path i.1)[i.2.val]'hia))
      (hj : U.preserve p ((U.doubled.path j.1)[j.2.val]'hjb))
      (he' : CutList.rank q (U.doubled.path i.1) i.2.val = CutList.rank q (U.doubled.path j.1) j.2.val) :
      i = j := by
    obtain ⟨e,i⟩ := i
    obtain ⟨f,j⟩ := j
    change e = f at heq
    subst f
    rcases lt_trichotomy i.val j.val with hlt|heq|hlt
    · exact ((CutList.rank_lt q _ hia hlt (decide_eq_true hi)).ne he').elim
    · exact congrArg (fun k : Fin ((U.doubled.inner e).length+1) => (⟨e,k⟩ : U.doubled.Gap)) (Fin.ext heq)
    exact ((CutList.rank_lt q _ hjb hlt (decide_eq_true hj)).ne he'.symm).elim
  exact aux _ _ he (U.in_range _) (U.in_range _) ha hb hr

end Split

end Diagram
end KiwiLean.R412.Routing
end

/-!
## a literal subdiagram of the refined split

For a removed midpoint the filtered path has the old pair;
for a retained midpoint it has the two new adjacent pairs.
The image includes their filtered indices, so different gaps
are distinguished even for loops or parallel edges.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Diagram

variable {V E Y W L : Type*} {H : Diagram V E} {K : Diagram W L}

namespace Split

variable (U : H.Split Y) (p : U.Gap → Prop)

def realizes (b : U.Gap × Bool) (x y : Y ⊕ U.Gap) :=
  ∃ g : (U.finer p).Gap, (g.1,g.2.val) = U.address p b ∧
    ((U.finer p).diagram.src g).val = x ∧ ((U.finer p).diagram.dst g).val = y

theorem segment (a : U.Gap × Bool) {i j : ℕ} (h : i = (U.doubledGap a).2.val)
    (hi : i < (U.doubled.path a.1.1).length) (hj : j < (U.doubled.path a.1.1).length)
    (lt : i < j) {x y : Y ⊕ U.Gap}
    (hx : (U.doubled.path a.1.1)[i] = x) (hy : (U.doubled.path a.1.1)[j] = y)
    (h₁ : U.preserve p x) (h₂ : U.preserve p y)
    (off : ∀ k (hk : k < (U.doubled.path a.1.1).length), i < k → k < j →
      ¬ U.preserve p ((U.doubled.path a.1.1)[k]'hk)) :
    U.realizes p a x y := by
  obtain ⟨g,he,hr,hu,hv⟩ := U.doubled.retain_pair (U.preserve p) (fun _ => trivial) a.1.1
    hi hj lt (Eq.mpr (congrArg (U.preserve p) hx) h₁)
    (Eq.mpr (congrArg (U.preserve p) hy) h₂) off
  exact ⟨g,Prod.ext he (by rw [h] at hr; exact hr),hu.trans hx,hv.trans hy⟩

theorem original (a : U.Gap) (ha : ¬p a) :
    U.realizes p (a,false) (.inl (U.diagram.src a)) (.inl (U.diagram.dst a)) := by
  obtain ⟨e,i⟩ := a
  have hi := i.isLt
  have hl := U.doubled_at_even e i.val (by rw [U.path_length];omega)
  have hr := U.doubled_at_even e (i.val+1) (by rw [U.path_length];omega)
  refine U.segment p _ (i := 2*i.val) (j := 2*(i.val+1)) rfl
    (by dsimp only; rw [U.doubled.path_length,U.doubled_len];omega)
    (by dsimp only; rw [U.doubled.path_length,U.doubled_len];omega)
    (by omega) hl hr trivial trivial ?_
  intro k hk h₀ h₁
  obtain rfl : k = 2*i.val+1 := by omega
  rw [U.doubled_at_odd e _ (Nat.le_of_lt_succ hi)]
  exact ha

theorem half₁ (a : U.Gap) (ha : p a) :
    U.realizes p (a,false) (.inl (U.diagram.src a)) (.inr a) := by
  obtain ⟨e,i⟩ := a
  have hi := i.isLt
  have hl := U.doubled_at_even e i.val (by rw [U.path_length];omega)
  have hr := U.doubled_at_odd e i.val (Nat.le_of_lt_succ hi)
  exact U.segment p _ (i := 2*i.val) (j := 2*i.val+1) rfl
    (by dsimp only; rw [U.doubled.path_length,U.doubled_len];omega)
    (by dsimp only; rw [U.doubled.path_length,U.doubled_len];omega)
    (by omega) hl hr trivial ha (by intros;omega)

theorem half₂ (a : U.Gap) (ha : p a) :
    U.realizes p (a,true) (.inr a) (.inl (U.diagram.dst a)) := by
  obtain ⟨e,i⟩ := a
  have hi := i.isLt
  have hl := U.doubled_at_odd e i.val (Nat.le_of_lt_succ hi)
  have hr := U.doubled_at_even e (i.val+1) (by rw [U.path_length];omega)
  exact U.segment p _ (i := 2*i.val+1) (j := 2*(i.val+1)) rfl
    (by dsimp only; rw [U.doubled.path_length,U.doubled_len];omega)
    (by dsimp only; rw [U.doubled.path_length,U.doubled_len];omega)
    (by omega) hl hr ha trivial (by intros;omega)

theorem realizes_all (a : U.Gap ⊕ {j // p j}) :
    U.realizes p (U.code p a)
      (U.includePoint p ((U.diagram.refineAt p).src a)).val
      (U.includePoint p ((U.diagram.refineAt p).dst a)).val := by
  rcases a with a|a
  · have hh : (U.diagram.refineAt p).dst (.inl a) =
        if h : p a then .inr ⟨a,h⟩ else .inl (U.diagram.dst a) := rfl
    rw [hh]
    split
    · exact U.half₁ p _ (by assumption)
    exact U.original p _ (by assumption)
  exact U.half₂ p _ a.property

def embedFiner : (U.diagram.refineAt p).IncidenceEmbedding (U.finer p).diagram where
  vertex := U.includePoint p
  edge := ⟨fun a => (U.realizes_all p a).choose,by
    intro a b h
    apply U.address_one p
    exact (U.realizes_all p a).choose_spec.1.symm.trans ((congrArg
      (fun g : (U.finer p).Gap => (g.1,g.2.val)) h).trans (U.realizes_all p b).choose_spec.1)⟩
  src a := Subtype.ext (U.realizes_all p a).choose_spec.2.1.symm
  dst a := Subtype.ext (U.realizes_all p a).choose_spec.2.2.symm

end Split

end Diagram
end KiwiLean.R412.Routing
end

/-!
## two selective cuts implement the three long-edge pieces

Refine every long input once. Refine just the right halves
once more. The first, middle and last pieces are respectively
the original name, the first extra name, and the second extra
name. Short edges use only the original name.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Diagram

variable {V E Y W L : Type*} {H : Diagram V E} {K : Diagram W L}

namespace Incisions

variable (S : Finset E)

def further : E ⊕ Long S → Prop := Sum.elim (fun _ => False) (fun _ => True)

def refinedTwice (H : Diagram V E) :=
  (H.refineAt (· ∉ S)).refineAt (further S)

def pin : Tripling.Cluster V (Long S) → (V ⊕ Long S) ⊕ {j // further S j}
  | .inl v => .inl (.inl v)
  | .inr (l,false) => .inl (.inr l)
  | .inr (l,true) => .inr ⟨.inr l,trivial⟩

def tile : Cells S → (E ⊕ Long S) ⊕ {j // further S j}
  | .inl e => .inl (.inl e.val)
  | .inr (l,0) => .inl (.inl l.val)
  | .inr (l,1) => .inl (.inr l)
  | .inr (l,2) => .inr ⟨.inr l,trivial⟩

theorem pin_injective : Function.Injective (pin (V := V) S) := by
  rintro (v|⟨l,b⟩) (w|⟨m,c⟩) h
  · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
  · cases c <;> simp [pin] at h
  · cases b <;> simp [pin] at h
  cases b <;> cases c <;> simp [pin] at h ⊢
  · exact h
  exact Sum.inr.inj (congrArg (fun q : {j // further S j} => q.val) h)

theorem tile_injective : Function.Injective (tile S) := by
  have hn (e : ↥S) (l : Long S) : e.val ≠ l.val := fun h => l.property (h ▸ e.property)
  rintro (e|⟨l,b⟩) (f|⟨m,c⟩) h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (Sum.inl.inj h)))
  · fin_cases c <;> simp [tile,hn] at h
  · fin_cases b <;> simp [tile,(hn f l).symm] at h
  fin_cases b <;> fin_cases c <;> simp [tile] at h ⊢
  · exact Subtype.ext h
  · exact h
  exact Sum.inr.inj (congrArg (fun q : {j // further S j} => q.val) h)

def tripleInto (H : Diagram V E) : (split H S).IncidenceEmbedding (refinedTwice S H) where
  vertex := ⟨pin S,pin_injective S⟩
  edge := ⟨tile S,tile_injective S⟩
  src := by
    rintro (e|⟨l,b⟩)
    · rfl
    fin_cases b <;> rfl
  dst := by
    rintro (e|⟨l,b⟩)
    · change (Sum.inl (.inl (H.dst e.val)) :
        (V ⊕ Long S) ⊕ {j // further S j}) = (refinedTwice S H).dst (.inl (.inl e.val))
      simp [refinedTwice,refineAt,further,e.property]
    fin_cases b
    · change (Sum.inl (.inr l) : (V ⊕ Long S) ⊕ {j // further S j}) =
        (refinedTwice S H).dst (.inl (.inl l.val))
      simp [refinedTwice,refineAt,further,l.property]
    · change (Sum.inr ⟨.inr l,trivial⟩ : (V ⊕ Long S) ⊕ {j // further S j}) =
        (refinedTwice S H).dst (.inl (.inr l))
      simp [refinedTwice,refineAt,further]
    rfl

end Incisions

end Diagram
end KiwiLean.R412.Routing
end

/-!
## every active tile sits in one actual first subdivision

Start with a used subdiagram of a split host. Place one cut on
each discarded short edge; ignore its complementary gap. Place
a first cut on every long edge and another on its right piece.
Unused gaps remain available for the eventual reinsertion.
All these operations refine the single split of the original
multigraph, rather than charging another subdivision oracle.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Diagram

variable {V E Y W L : Type} {H : Diagram V E} {K : Diagram W L}

variable {V₀ E₀ : Type} {H₀ : Diagram V₀ E₀}

def Drawn (H : Diagram V E) (H₀ : Diagram V₀ E₀) :=
  ∃ (Y : Type) (_ : Fintype Y) (U : H₀.Split Y), Nonempty (H.IncidenceEmbedding U.diagram)

namespace Drawn

theorem of_embedding [Fintype Y] (U : H₀.Split Y) (a : H.IncidenceEmbedding U.diagram) :
    H.Drawn H₀ := ⟨Y,‹_›,U,⟨a⟩⟩

theorem sub (h : H.Drawn H₀) (a : K.IncidenceEmbedding H) : K.Drawn H₀ := by
  obtain ⟨Y,hY,U,⟨b⟩⟩ := h
  exact ⟨Y,hY,U,⟨a.comp b⟩⟩

variable [Fintype E₀]

theorem cut (h : H.Drawn H₀) (p : E → Prop) : (H.refineAt p).Drawn H₀ := by
  obtain ⟨Y,hY,U,⟨b⟩⟩ := h
  let _ : Fintype Y := hY
  exact of_embedding (U.finer (b.cuts p)) ((b.refined p).comp (U.embedFiner (b.cuts p)))

theorem stub (h : H.Drawn H₀) (D : Finset E) : (H.stub D).Drawn H₀ :=
  (h.cut (· ∈ D)).sub (H.stubInto D)

theorem triple (h : H.Drawn H₀) (S : Finset E) : (Incisions.split H S).Drawn H₀ :=
  ((h.cut (· ∉ S)).cut (Incisions.further S)).sub (Incisions.tripleInto S H)

theorem posts (h : H.Drawn H₀) (w : E → ℝ) (S : Finset E) :
    (Posts.graph H w S).Drawn H₀ :=
  (h.stub (H.deleted w S)).triple S

theorem oriented (h : H.Drawn H₀) (w : E → ℝ) (S : Finset E) :
    ∃ (Y : Type) (_ : Fintype Y) (U : H₀.Split Y) (flip : U.Gap → Bool),
      Nonempty (((Posts.graph H w S).turn (Posts.graph H w S).turnAtLeaf).IncidenceEmbedding
        (U.diagram.turn flip)) := by
  obtain ⟨Y,hY,U,⟨a⟩⟩ := h.posts w S
  let b := (Posts.graph H w S).turnAtLeaf
  exact ⟨Y,hY,U,a.extendBits b,⟨a.turnInside b⟩⟩

end Drawn

#print axioms Split.embedFiner
#print axioms Incisions.tripleInto
#print axioms Drawn.oriented

end Diagram
end KiwiLean.R412.Routing
end

