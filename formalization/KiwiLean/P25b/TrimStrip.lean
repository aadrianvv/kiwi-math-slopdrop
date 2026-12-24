import KiwiLean.P25b.StageReserve

/-! R408 §6. Keep a subset of the leaves on a rigid strip and
replace the subtree at its end. Each surviving fork in the strip
came from a fork in the original strip, and an empty selection
turns the whole strip into a sequence of unary nodes. -/
namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {Q : Finset (Products P)}
  {N T k : ℕ} {ops : Finset (Branch (Colours P))}
  {x y z : Picture Q N} {L : Context P} {w : List Event}

structure Trim (ops : Finset (Branch (Colours P))) (V : Finset α) (T k : ℕ) (w : List Event)
    (x y : Picture Q N) (L : Context P) (z u : Picture Q N) : Prop where
  live : Live ops u
  safe : Every (Safe T k) u false w
  top : u.top = x.top
  raw : u.raw = (L.restrict V).fill z.raw
  budget : u.branches + y.branches ≤ x.branches + z.branches
  retain : z.branches ≤ u.branches
  empty : L.labels ∩ V = ∅ → u.branches = z.branches
  kept : (L.labels ∩ V).Nonempty → z.branches < u.branches

omit [DecidableEq α] in
theorem Strip.safe_end (s : Strip k x y L) (h : Every (Safe T k) x false w) :
    Every (Safe T k) y false w := by
  induction s with
  | nil => exact h
  | pass _ _ ih => exact ih (h.2.shift (Cheaper.drop ..))
  | left _ _ ih => exact ih (h.2.1.shift (Cheaper.drop ..))
  | right _ _ ih => exact ih (h.2.2.shift (Cheaper.drop ..))

theorem Strip.trim (s : Strip k x y L) (v : Live ops x) (h : Every (Safe T k) x false w)
    (vz : Live ops z) (hz : Every (Safe T k) z false w) (zt : z.top = y.top) (V : Finset α) :
    ∃ u, Trim ops V T k w x y L z u := by
  induction s with
  | nil =>
    exact ⟨z,vz,hz,zt,rfl,(Nat.add_comm ..).le,le_rfl,fun _ => rfl,
      by simp [Context.labels]⟩
  | @pass a C t y D high rest ih =>
    cases v with
    | pass empty st sub =>
      obtain ⟨u,r⟩ := ih sub (h.2.shift (Cheaper.drop ..)) zt
      refine ⟨.pass a (C.restrict V) u,.pass ?_ ?_ r.live,
        ⟨h.1,r.safe.shift (Cheaper.high high w)⟩,rfl,?_,r.budget,r.retain,?_,?_⟩
      · simp [Context.labels_restrict,empty]
      · rw [r.top,Context.prod_restrict]; exact st
      · rw [Picture.raw,r.raw,show Context.restrict V (C++D) = C.restrict V ++ D.restrict V
            by simp [Context.restrict],Context.fill_append]
      · rw [Context.labels_append,empty,empty_union]; exact r.empty
      · rw [Context.labels_append,empty,empty_union]; exact r.kept
  | @left a o t y side D high rest ih =>
    cases v with
    | fork mem st rt sub other =>
      obtain ⟨u,r⟩ := ih sub (h.2.1.shift (Cheaper.drop ..)) zt
      have paths := r.safe.shift (Cheaper.high high w)
      have lab : Context.labels (⟨o,true,side.raw⟩ :: D) ∩ V =
          side.raw.labels ∩ V ∪ D.labels ∩ V := union_inter_distrib_right ..
      rcases eq_empty_or_nonempty (side.raw.labels ∩ V) with empty|ne
      · let l : Layer P := ⟨o,true,side.raw.restrict V⟩
        refine ⟨.pass a [l] u,.pass ?_ ?_ r.live,⟨h.1,paths⟩,rfl,?_,?_,r.retain,?_,?_⟩
        · simp [Context.labels,l,Display.labels_restrict,empty]
        · rw [r.top,Context.prod_cons,Context.prod_nil,mul_one]; exact st
        · rw [Picture.raw,r.raw]; rfl
        · simp only [branches]; have := r.budget; omega
        · rw [lab,empty,empty_union]; exact r.empty
        · rw [lab,empty,empty_union]; exact r.kept
      obtain ⟨p,c⟩ := other.crop V ne
      refine ⟨.fork a o u p,.fork mem (by rw [r.top]; exact st) (by rw [c.top]; exact rt)
        r.live c.live,⟨h.1,paths,c.paths _ _ _ h.2.2⟩,rfl,?_,?_,?_,?_,?_⟩
      · rw [Picture.raw,r.raw,c.raw]
        rfl
      · simp only [branches]; have := r.budget; have := c.less; omega
      · rw [branches]; have := r.retain; omega
      · rw [lab]; intro e; exact (ne.ne_empty (union_eq_empty.mp e).1).elim
      · rw [branches]; have := r.retain; omega
  | @right a o t y side D high rest ih =>
    cases v with
    | fork mem rt st other sub =>
      obtain ⟨u,r⟩ := ih sub (h.2.2.shift (Cheaper.drop ..)) zt
      have paths := r.safe.shift (Cheaper.high high w)
      have lab : Context.labels (⟨o,false,side.raw⟩ :: D) ∩ V =
          side.raw.labels ∩ V ∪ D.labels ∩ V := union_inter_distrib_right ..
      rcases eq_empty_or_nonempty (side.raw.labels ∩ V) with empty|ne
      · let l : Layer P := ⟨o,false,side.raw.restrict V⟩
        refine ⟨.pass a [l] u,.pass ?_ ?_ r.live,⟨h.1,paths⟩,rfl,?_,?_,r.retain,?_,?_⟩
        · simp [Context.labels,l,Display.labels_restrict,empty]
        · rw [r.top,Context.prod_cons,Context.prod_nil,mul_one]; exact st
        · rw [Picture.raw,r.raw]; rfl
        · simp only [branches]; have := r.budget; omega
        · rw [lab,empty,empty_union]; exact r.empty
        · rw [lab,empty,empty_union]; exact r.kept
      obtain ⟨p,c⟩ := other.crop V ne
      refine ⟨.fork a o p u,.fork mem (by rw [c.top]; exact rt) (by rw [r.top]; exact st)
        c.live r.live,⟨h.1,c.paths _ _ _ h.2.1,paths⟩,rfl,?_,?_,?_,?_,?_⟩
      · rw [Picture.raw,r.raw,c.raw]
        change _ = Layer.fill ⟨o,false,side.raw.restrict V⟩ _
        rw [Layer.fill]
        congr 1
        funext b
        cases b <;> rfl
      · simp only [branches]; have := r.budget; have := c.less; omega
      · rw [branches]; have := r.retain; omega
      · rw [lab]; intro e; exact (ne.ne_empty (union_eq_empty.mp e).1).elim
      · rw [branches]; have := r.retain; omega

#print axioms Strip.trim
end KiwiLean.P25b.Surgery.Picture
