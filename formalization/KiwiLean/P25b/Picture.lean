import KiwiLean.P25b.HistoryTree
import KiwiLean.P25b.Restrict

/-! R408 §6. Display only the part of the tree with data. Unary
edges retain the entire underlying context, with empty side data.
A guard records two such edges, the second elastic. Binary nodes
always retain their original two input operations. -/
noncomputable section
namespace KiwiLean.P25b.Surgery
open Normalize Finset
set_option autoImplicit false

universe u

inductive Picture {α : Type u} {P : Base α} (Q : Finset (Products P)) (N : ℕ) where
  | tip (a : Stamp Q N) (c : Colours P 1) (z : α)
  | pass (a : Stamp Q N) (L : Context P) (t : Picture Q N)
  | gate (a : Stamp Q N) (L : Context P) (t : Picture Q N)
  | fork (a : Stamp Q N) (o : Branch (Colours P)) (l r : Picture Q N)

variable {α : Type u} {P : Base α} {Q : Finset (Products P)} {N : ℕ}
    {ops : Finset (Branch (Colours P))}

namespace Picture

def top : Picture Q N → Stamp Q N
  | tip a _ _ | pass a _ _ | gate a _ _ | fork a _ _ _ => a

def raw : Picture Q N → Display P
  | tip _ c z => .leaf (some (c,z))
  | pass _ L t => L.fill t.raw
  | gate _ L t => L.fill (L.fill t.raw)
  | fork _ o l r => .fork o (fun b => if b then l.raw else r.raw)

variable [DecidableEq α]

inductive Live (ops : Finset (Branch (Colours P))) : Picture Q N → Prop
  | tip {a c z} : Live ops (.tip a c z)
  | pass {a L t} (empty : L.labels = ∅) (step : Step a t.top (Context.prod L))
      (sub : Live ops t) : Live ops (.pass a L t)
  | gate {a L t} (empty : L.labels = ∅) (match' : a = t.top)
      (step : Step a a (Context.prod L)) (sub : Live ops t) : Live ops (.gate a L t)
  | fork {a o l r} (mem : o ∈ ops) (left : Step a l.top (o.edge true))
      (right : Step a r.top (o.edge false)) (fst : Live ops l) (snd : Live ops r) :
      Live ops (.fork a o l r)

theorem Live.nonempty {t : Picture Q N} (v : Live ops t) : t.raw.labels.Nonempty := by
  induction v with
  | tip => simp [raw,Display.labels]
  | pass empty _ _ ih => simpa only [raw,Context.labels_fill,empty,empty_union]
  | gate empty _ _ _ ih => simpa only [raw,Context.labels_fill,empty,empty_union]
  | fork _ _ _ _ _ ih _ =>
    simp only [raw,Display.labels,↓reduceIte]
    exact ih.mono subset_union_left

theorem Live.suppress {a b : Stamp Q N} {L R : Context P} {t : Picture Q N}
    (h : Live ops (Picture.pass a L (Picture.pass b R t))) (le : min a.level t.top.level ≤ b.level) :
    Live ops (Picture.pass a (L++R) t) ∧ (Picture.pass a (L++R) t).raw = (Picture.pass a L (Picture.pass b R t)).raw := by
  cases h with
  | pass e p v =>
    cases v with
    | pass f q sub =>
      refine ⟨.pass ?_ ?_ sub,by simp only [raw,Context.fill_append]⟩
      · rw [Context.labels_append,e,f,empty_union]
      rw [Context.prod_append]
      exact Step.suppress (b := b) p q le

end Picture

variable [DecidableEq α]

omit [DecidableEq α] in
private theorem join_raw (o : Branch (Colours P)) (kids : Bool → Display P) (b : Bool) :
    Layer.fill ⟨o,b,kids (!b)⟩ (kids b) = .fork o kids := by
  unfold Layer.fill
  congr 1
  funext i
  cases i <;> cases b <;> rfl

theorem Ink.live {t : Display P} {a : Stamp Q N} (ink : Ink ops t a)
    (ne : t.labels.Nonempty) :
    ∃ x : Picture Q N, x.top = a ∧ x.raw = t ∧ x.Live ops := by
  induction ink with
  | @leaf c a =>
    rcases c with _|⟨c,z⟩
    · simp [Display.labels] at ne
    exact ⟨.tip a c z,rfl,rfl,.tip⟩
  | @fork o kids a mem d link _ ih =>
    have unary (b : Bool) (pos : (Display.labels (kids b)).Nonempty) (empty : Display.labels (kids (!b)) = ∅) :
        ∃ x : Picture Q N, x.top = a ∧ x.raw = .fork o kids ∧ x.Live ops := by
      obtain ⟨x,xt,eq,v⟩ := ih b pos
      let l : Layer P := ⟨o,b,kids (!b)⟩
      refine ⟨.pass a [l] x,rfl,?_,.pass ?_ ?_ v⟩
      · rw [Picture.raw,eq,Context.fill_cons,Context.fill_nil]
        exact join_raw o kids b
      · change Display.labels (kids (!b)) ∪ ∅ = ∅
        rw [empty,empty_union]
      rw [Context.prod_cons,Context.prod_nil,mul_one,xt]
      exact link b
    rw [Display.labels] at ne
    rcases eq_empty_or_nonempty (Display.labels (kids true)) with empty|l
    · rw [empty,empty_union] at ne
      exact unary false ne empty
    rcases eq_empty_or_nonempty (Display.labels (kids false)) with empty|r
    · exact unary true l empty
    obtain ⟨x,xt,ex,hx⟩ := ih true l
    obtain ⟨y,yt,ey,hy⟩ := ih false r
    refine ⟨.fork a o x y,rfl,?_,.fork mem (by rw [xt]; exact link true)
      (by rw [yt]; exact link false) hx hy⟩
    rw [Picture.raw,ex,ey]
    congr 1
    funext b
    cases b <;> rfl

#print axioms Ink.live
end KiwiLean.P25b.Surgery
