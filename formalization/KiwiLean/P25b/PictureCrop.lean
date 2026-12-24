import KiwiLean.P25b.Graft
import KiwiLean.P25b.StageMass
import KiwiLean.P25b.PicturePaths

/-! R408 §6. Prune a displayed tree by keeping a nonempty selection
of its leaves. The true top record is retained and a guard survives
whole whenever any of its descendants survive. All surviving paths
have the same sequence of levels as before pruning. -/
namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {Q : Finset (Products P)}
    {N : ℕ} {ops : Finset (Branch (Colours P))} {t : Picture Q N}

theorem Live.tips_card (v : Live ops t) {A : State P} {V : Finset α} {d : α → α}
    (h : Render t.raw A V d) : t.tips = V.card := by
  induction v generalizing A V d with
  | tip =>
    rw [← h.labels]
    simp [tips,raw,Display.labels]
  | pass empty _ _ ih =>
    rw [raw] at h
    obtain ⟨_,_,_,_,sub,_⟩ := h.peel
    rw [← h.labels,Context.labels_fill,empty,empty_union]
    exact ih sub
  | gate empty _ _ _ ih =>
    rw [raw] at h
    obtain ⟨_,_,_,_,r,_⟩ := h.peel
    obtain ⟨_,_,_,_,sub,_⟩ := r.peel
    rw [← h.labels,Context.labels_fill,empty,empty_union,Context.labels_fill,empty,empty_union]
    exact ih sub
  | fork _ _ _ _ _ l r =>
    rw [raw] at h
    cases h with
    | fork _ _ eq dis x y _ _ =>
      rw [tips,l x,r y,eq,card_union_of_disjoint dis]

theorem restrict_layer (l : Layer P) (V : Finset α) (t : Display P) :
    (l.fill t).restrict V =
      Layer.fill {l with side := l.side.restrict V} (t.restrict V) := by
  rw [Layer.fill,Display.restrict,Layer.fill]
  congr 1
  funext b
  simp only
  split <;> rfl

theorem restrict_fill (L : Context P) (V : Finset α) (t : Display P) :
    (L.fill t).restrict V = (L.restrict V).fill (t.restrict V) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [Context.fill_cons,restrict_layer,ih]
    rfl

def Preserved (v u : Picture Q N) :=
  ∀ (R : List Event → Prop) b w, Every R v b w → Every R u b w

structure Crop (ops : Finset (Branch (Colours P))) (V : Finset α)
    (t u : Picture Q N) : Prop where
  live : Live ops u
  top : u.top = t.top
  raw : u.raw = t.raw.restrict V
  less : u.branches ≤ t.branches
  paths : Preserved t u

theorem Live.crop (v : Live ops t) (V : Finset α)
    (ne : (t.raw.labels ∩ V).Nonempty) : ∃ u, Crop ops V t u := by
  induction v with
  | @tip a c z =>
    have hz : z ∈ V := by
      obtain ⟨x,hx⟩ := ne
      obtain ⟨m,r⟩ := mem_inter.mp hx
      exact (mem_singleton.mp m : x = z) ▸ r
    exact ⟨.tip a c z,.tip,rfl,by rw [Picture.raw,Display.restrict,ite_eq_left hz],
      le_rfl,fun _ _ _ p => p⟩
  | @pass a L t empty step sub ih =>
    rw [Picture.raw,Context.labels_fill,empty,empty_union] at ne
    obtain ⟨u,h⟩ := ih ne
    refine ⟨.pass a (L.restrict V) u,.pass ?_ ?_ h.live,rfl,?_,h.less,?_⟩
    · simp [Context.labels_restrict,empty]
    · rw [h.top,Context.prod_restrict]; exact step
    · rw [Picture.raw,Picture.raw,restrict_fill,h.raw]
    exact fun R _ _ p => ⟨p.1,h.paths R _ _ p.2⟩
  | @gate a L t empty eq step sub ih =>
    simp only [Picture.raw,Context.labels_fill,empty,empty_union] at ne
    obtain ⟨u,h⟩ := ih ne
    refine ⟨.gate a (L.restrict V) u,.gate ?_ (eq.trans h.top.symm) ?_ h.live,
      rfl,?_,le_rfl,?_⟩
    · simp [Context.labels_restrict,empty]
    · rw [Context.prod_restrict]; exact step
    · simp only [Picture.raw,restrict_fill,h.raw]
    exact fun R _ _ p => ⟨p.1,p.2.1,h.paths R _ _ p.2.2⟩
  | @fork a o l r mem left right _ _ il ir =>
    simp only [Picture.raw,Display.labels,↓reduceIte,Bool.false_eq_true,union_inter_distrib_right] at ne
    rcases eq_empty_or_nonempty (l.raw.labels ∩ V) with el|hl
    · rw [el,empty_union] at ne
      obtain ⟨u,h⟩ := ir ne
      let f : Layer P := ⟨o,false,l.raw.restrict V⟩
      refine ⟨.pass a [f] u,.pass ?_ ?_ h.live,rfl,?_,?_,?_⟩
      · simp [Context.labels,f,Display.labels_restrict,el]
      · rw [h.top,Context.prod_cons,Context.prod_nil,mul_one]; exact right
      · rw [Picture.raw,Picture.raw,Display.restrict,Context.fill_cons,Context.fill_nil,Layer.fill,h.raw]
        congr 1
        funext b
        cases b <;> rfl
      · exact h.less.trans (by simp only [branches]; omega)
      exact fun R _ _ p => ⟨p.1,h.paths R _ _ p.2.2⟩
    obtain ⟨u,h⟩ := il hl
    rcases eq_empty_or_nonempty (r.raw.labels ∩ V) with er|hr
    · let f : Layer P := ⟨o,true,r.raw.restrict V⟩
      refine ⟨.pass a [f] u,.pass ?_ ?_ h.live,rfl,?_,?_,?_⟩
      · simp [Context.labels,f,Display.labels_restrict,er]
      · rw [h.top,Context.prod_cons,Context.prod_nil,mul_one]; exact left
      · rw [Picture.raw,Picture.raw,Display.restrict,Context.fill_cons,Context.fill_nil,Layer.fill,h.raw]
        congr 1
        funext b
        cases b <;> rfl
      · exact h.less.trans (by simp only [branches]; omega)
      exact fun R _ _ p => ⟨p.1,h.paths R _ _ p.2.1⟩
    obtain ⟨w,g⟩ := ir hr
    refine ⟨.fork a o u w,.fork mem (by rw [h.top]; exact left) (by rw [g.top]; exact right)
      h.live g.live,rfl,?_,?_,?_⟩
    · rw [Picture.raw,Picture.raw,Display.restrict,h.raw,g.raw]
      congr 1
      funext b
      cases b <;> rfl
    · simp only [branches]; exact Nat.add_le_add_right (Nat.add_le_add h.less g.less) _
    exact fun R _ _ p => ⟨p.1,h.paths R _ _ p.2.1,g.paths R _ _ p.2.2⟩

#print axioms Live.crop
end KiwiLean.P25b.Surgery.Picture
