import KiwiLean.P25b.TrimStrip

/-! R408 §6. Duplicate an eligible strip, performing both restrictions
and inserting the guarded transfer. The top part retains at least
one branching, but strictly fewer than before. -/
namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {Q : Finset (Products P)}
  {N T k : ℕ} {ops : Finset (Branch (Colours P))}
  {x y : Picture Q N} {L : Context P} {w : List Event} {b : Bool}

theorem Strip.marked (h : Strip k x y L) (v : Live ops x) (lt : y.branches < x.branches) :
    L.labels.Nonempty := by
  induction h with
  | nil => exact (lt_irrefl _ lt).elim
  | pass _ _ ih =>
    cases v with
    | pass _ _ sub =>
      rw [Context.labels_append]
      exact (ih sub lt).mono subset_union_right
  | left =>
    cases v with
    | fork _ _ _ _ side => exact side.nonempty.mono subset_union_left
  | right =>
    cases v with
    | fork _ _ _ side _ => exact side.nonempty.mono subset_union_left

theorem Eligible.copy [Infinite α] [Countable α] (laws : TupleLaws P.G)
    (o : ∀ n, Finite (TupleOrbits P.G α n))
    {A : State P} {V : Finset α} {d : α → α} (go : Eligible k x)
    (live : Live ops x) (r : Faithful x.raw A V d)
    (budget : Every (Safe T k) x b w) :
    ∃ t : Picture Q N, t.top = x.top ∧ Live ops t ∧ Every (Safe T k) t b w ∧
      0 < t.branches ∧ t.branches < x.branches ∧
      ∃ g ∈ A.H, Faithful t.raw A V (g ∘ d) := by
  obtain ⟨y,z,u,L,M,R,e,l,m,s,hk,xy,yz,zu,by',bz,bu,le,me,re,id⟩ := go
  have full := (l.append m).append s
  have rr := r
  rw [full.raw_eq] at rr
  obtain ⟨U,W,_,front,back,dis,d',faith,g,hg,eq⟩ := Faithful.split laws o rr le me re id
  let D := L++M++R
  have cost : Context.prod D = e := by simp only [D,Context.prod_append,le,me,re,id]
  have xu := xy.trans (yz.trans zu)
  have link := full.step live hk (by rw [← xu,hk]) (by omega)
  rw [← xu,cost] at link
  have top := budget.start hk false
  have middle := l.safe_end top
  have last := m.safe_end middle
  have end' := s.safe_end last
  have vl := l.to_end live
  have vm := m.to_end vl
  have vu := s.to_end vm
  obtain ⟨lower,h⟩ := full.trim live top vu end' rfl W
  let bridge := gate x.top (Context.restrict ∅ D) lower
  have valid : Live ops bridge := by
    refine .gate ?_ h.top.symm ?_ h.live
    · simp [Context.labels_restrict]
    rw [Context.prod_restrict,cost]
    exact link
  have safe : Every (Safe T k) bridge false w := by
    have nest := Cheaper.high hk.ge w
    have inner := Cheaper.high hk.ge (visit x.top.level false w)
    have one := top.here
    exact ⟨one,inner.transfer one,
      ((h.safe.start (by rw [h.top,hk]) true).shift nest).shift inner⟩
  obtain ⟨r',hr⟩ := s.trim vm last valid safe xu U
  have none : R.labels ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp (dis.symm.mono_left back)
  have gone : r'.branches = 0 := hr.empty none
  obtain ⟨m',hm⟩ := m.trim vl middle hr.live hr.safe hr.top U
  obtain ⟨t,ht⟩ := l.trim live top hm.live hm.safe hm.top U
  have present : (L.labels ∩ U).Nonempty := by
    rw [inter_eq_left.mpr front]
    exact l.marked live by'
  have strict := ht.kept present
  have small := ht.budget
  have smaller := hm.budget
  refine ⟨t,ht.top,ht.live,ht.safe.start (by rw [ht.top,hk]) b,by omega,by omega,g,hg,?_⟩
  have expanded : t.raw = Context.duplicate D U W u.raw := by
    rw [ht.raw,hm.raw,hr.raw,show bridge.raw =
        (Context.restrict ∅ D).fill ((Context.restrict ∅ D).fill lower.raw) from rfl,h.raw]
    simp only [Context.duplicate,D,Context.restrict,List.map_append,Context.fill_append]
  rw [expanded]
  exact faith.congr eq

#print axioms Eligible.copy
end KiwiLean.P25b.Surgery.Picture
