import KiwiLean.P25b.Corridor

/-! R408 §7. A finite equality alphabet and certified priority
diagrams for actual displayed nodes. Dummy leaves are rigid and
stay at the same true level, so a stretch ending there carries no
unrecorded product. -/

namespace KiwiLean.P25b.Surgery
open Decode Normalize Finset
set_option autoImplicit false

universe u v
variable {α : Type u} {P : Base α} {Q : Finset (Products P)}
    {ops : Finset (Branch (Colours P))} {X : Type v} {l : α → X}
    {N D T : ℕ}

abbrev Key (ops : Finset (Branch (Colours P))) (Q : Finset (Products P)) :=
  Colours P 1 ⊕ (↥Q × Bool) ⊕ ↥ops

def book (ops : Finset (Branch (Colours P))) (Q : Finset (Products P)) :
    Alphabet (Key ops Q) (Colours P) where
  node
    | .inl _ => ⟨fun _ => 1, fun _ _ _ _ => none⟩
    | .inr (.inl (p,_)) => ⟨fun b => if b then p.val else 1, fun _ _ _ _ => none⟩
    | .inr (.inr op) => op.val
  elastic
    | .inr (.inl (_,b)), true => b
    | _, _ => false
  atom
    | .inl c => some c
    | _ => none

theorem dummy_tag (h : Fin N) (b : Bool) (w : List Event)
    (ok : Limited T N (visit h b w)) :
    ∃ j, Edge (tagged h b w ok) j ∧ j.level = h ∧ j.head = false := by
  let v := visit h b w
  have pos : 0 < count N v := by
    unfold v visit
    rw [count,ite_eq_left h.isLt]
    omega
  have tp : 0 < T := by
    by_contra! eq
    have zero : ∀ i, bound T i = 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [bound,ih,mul_zero,add_zero]; omega
    exact (pos.trans_le (ok N le_rfl)).ne (zero N).symm
  have below (k : Fin N) : count k v + 1 ≤ bound T N := by
    apply le_trans _ (bound_mono T k.isLt)
    rw [bound,Nat.succ_mul]
    have s : count k v ≤ bound T k := ok k k.isLt.le
    omega
  let j : Tag N (bound T N+1) :=
    ⟨h,false,⟨count N v,Nat.lt_succ_of_le (ok N le_rfl)⟩,
      fun k => ⟨count k v + if h < k then 1 else 0,by have := below k; split <;> omega⟩⟩
  refine ⟨j,⟨?_,fun _ _ => rfl⟩,rfl,rfl⟩
  intro _
  change count N v = count N v - 1 + 1
  omega

variable [DecidableEq α]

def Document (ops : Finset (Branch (Colours P))) (l : α → X)
    (t : Display P) (a : Stamp Q N) (h : Tag N D) :=
  ∃ x : Diagram N D (Key ops Q) X, tag x = h ∧ Proper (book ops Q) x ∧
    Corridor (book ops Q) x a ∧ Semantics (book ops Q) l x t

namespace Document
variable {t s : Display P} {a b c : Stamp Q N} {h i j : Tag N D}

theorem point {v : Colours P 1} {z : α} (eq : h.level = a.level) :
    Document ops l (.leaf (some (v,z))) a h :=
  ⟨.leaf h.priority ((h,.inl v),some (l z)),rfl,Proper.leaf (a := ((h,(.inl v : Key ops Q)),some (l z))),.leaf eq,
    Semantics.point (h := h) (a := (.inl v : Key ops Q)) (B := book ops Q) rfl⟩

theorem fork {o : Branch (Colours P)} (mem : o ∈ ops) (level : h.level = a.level)
    (left : Step a b (o.edge true)) (right : Step a c (o.edge false))
    (fst : Document ops l t b i) (snd : Document ops l s c j)
    (first : Edge h i) (second : Edge h j) (fi : i.head = false) (fj : j.head = false) :
    Document ops l (.fork o (fun d => if d then t else s)) a h := by
  let k : Key ops Q := .inr (.inr ⟨o,mem⟩)
  obtain ⟨x,rfl,p,q,u⟩ := fst
  obtain ⟨y,rfl,r,s',v⟩ := snd
  refine ⟨.fork h.priority ((h,k),none) x y,rfl,
    Proper.fork (a := ((h,k),none)) ?_ ?_,
    .fork level q s' left right,Semantics.fork (a := k) (h := h) (fun _ => rfl) u v⟩
  · intro dir
    cases dir
    · exact s'.link second level fj (by simp [k,book]) right
    exact q.link first level fi (by simp [k,book]) left
  intro dir
  cases dir
  · exact r
  exact p

theorem pass {L : Context P} {d : Bool} {w : List Event}
    {ok : Limited T N (visit a.level d w)}
    {i : Tag N (bound T N+1)} (empty : L.labels = ∅)
    (step : Step a b (Context.prod L)) (child : Document ops l t b i)
    (edge : Edge (tagged a.level d w ok) i) (sync : i.head = true → b.level = a.level) :
    Document ops l (L.fill t) a (tagged a.level d w ok) := by
  obtain ⟨x,rfl,p,q,u⟩ := child
  let h := tagged a.level d w ok
  let k : Key ops Q := .inr (.inl (⟨Context.prod L,step.mem⟩,(tag x).head))
  obtain ⟨j,dummy,level,flag⟩ := dummy_tag a.level d w ok
  refine ⟨.fork h.priority ((h,k),none) x (.leaf j.priority ((j,k),none)),rfl,
    Proper.fork (a := ((h,k),none)) ?_ ?_,
    .pass rfl level q step rfl,Semantics.pass (a := k) (h := h) (j := j) empty rfl u⟩
  · intro dir
    cases dir
    · exact ⟨dummy,flag,fun he => False.elim (Bool.false_ne_true he),
        fun he => False.elim (Bool.false_ne_true he)⟩
    exact q.link edge rfl rfl sync step
  intro dir
  cases dir
  · exact Proper.leaf (a := ((j,k),none))
  exact p

end Document
#print axioms Document.pass
#print axioms Document.fork
end KiwiLean.P25b.Surgery
