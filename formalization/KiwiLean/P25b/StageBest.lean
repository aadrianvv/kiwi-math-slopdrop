import KiwiLean.P25b.LocalCopy

/-! R408 §6. A replacement lowering the local charge, or shortening
an equally costly representation, also improves its enclosing tree.
Consequently a minimizer at the root is minimal at every node. -/
namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

universe u
variable {α : Type u} [DecidableEq α] {P : Base α} {Q : Finset (Products P)}
  {N T k B m : ℕ} {ops : Finset (Branch (Colours P))}
  {x y : Picture Q N} {w : List Event} {b : Bool}

def Less (B m : ℕ) (u v : Picture Q N) :=
  mass B u m < mass B v m ∨ (mass B u m = mass B v m ∧ u.size < v.size)

structure Best (ops : Finset (Branch (Colours P))) (T k B m : ℕ) (x : Picture Q N)
    (b : Bool) (w : List Event) : Prop where
  live : Live ops x
  safe : Every (Safe T k) x b w
  low : x.tips ≤ m
  high : m < B
  min : ∃ A V d, Faithful x.raw A V d ∧
    ∀ y : Picture Q N, y.top = x.top → Live ops y → Every (Safe T k) y b w →
      ∀ g ∈ A.H, Faithful y.raw A V (g ∘ d) → ¬Less B m y x

namespace Best
variable (h : Best ops T k B m x b w)
include h

theorem descend {u : Picture Q N} {c : Bool} {v : List Event} {j : ℕ}
    (vu : Live ops u) (su : Every (Safe T k) u c v) (lo : u.tips ≤ j) (hi : j < B)
    (L : Context P) (eq : x.raw = L.fill u.raw)
    (plug : Picture Q N → Picture Q N)
    (replace : ∀ t, t.top = u.top → Live ops t → Every (Safe T k) t c v →
      t.tips = u.tips → Less B j t u →
      (plug t).raw = L.fill t.raw ∧ (plug t).top = x.top ∧ Live ops (plug t) ∧
        Every (Safe T k) (plug t) b w ∧ Less B m (plug t) x) :
    Best ops T k B j u c v := by
  obtain ⟨A,V,d,old,best⟩ := h.min
  rw [eq] at old
  obtain ⟨A',d',faith,lift⟩ := old.graft
  refine ⟨vu,su,lo,hi,A',_,d',faith,?_⟩
  intro t same live safe g hg new lower
  have count := (live.tips_card new.1).trans (vu.tips_card faith.1).symm
  obtain ⟨raw,top,val,budget,less⟩ := replace t same live safe count lower
  obtain ⟨q,hq,move⟩ := lift _ g hg new
  rw [← raw] at move
  exact best _ top val budget _ hq move less

theorem no_copy [Infinite α] [Countable α] (laws : TupleLaws P.G)
    (o : ∀ n, Finite (TupleOrbits P.G α n)) : ¬Eligible k x := by
  intro go
  obtain ⟨A,V,d,old,best⟩ := h.min
  obtain ⟨t,top,v,budget,pos,lt,g,hg,new⟩ := go.copy laws o h.live old h.safe
  have eq := (v.tips_card new.1).trans (h.live.tips_card old.1).symm
  exact best t top v budget g hg new (.inl
    (cheaper (eq.le.trans h.low) (eq.le.trans_lt (h.low.trans_lt h.high)) lt pos))

theorem no_reduce : ¬Reducible x := by
  intro red
  obtain ⟨A,V,d,old,best⟩ := h.min
  have live := h.live
  have safe := h.safe
  cases x with
  | tip | fork | gate => exact red
  | pass a L t =>
    cases t with
    | tip | fork | gate => exact red
    | pass c R t =>
      obtain ⟨v,raw⟩ := Live.suppress live red
      refine best (Picture.pass a (L ++ R) t) rfl v ⟨safe.1,safe.2.2.shift (Cheaper.drop ..)⟩ 1 A.H.one_mem ?_
        (.inr ⟨rfl,?_⟩)
      · rw [← raw] at old
        exact old
      simp only [size]; omega

omit h in
theorem all (test : Picture Q N → Prop)
    (local_test : ∀ {m} {z : Picture Q N} {b w}, Best ops T k B m z b w → test z)
    (h : Best ops T k B m x b w) : AllNodes test x := by
  have here := local_test h
  have val := h.live
  have ok := h.safe
  have lo := h.low
  have hi := h.high
  induction x generalizing b w m with
  | tip => exact here
  | pass a L t ih =>
    cases val with
    | pass empty step sub =>
      have q := h.descend sub ok.2 lo hi L rfl (fun u => Picture.pass a L u) (by
        intro u top v s _ cost
        refine ⟨rfl,rfl,.pass empty (by rw [top]; exact step) v,⟨ok.1,s⟩,?_⟩
        simp only [Less,mass,size] at cost ⊢
        omega)
      exact ⟨here,ih q (local_test q) q.live q.safe q.low q.high⟩
  | gate a L t ih =>
    cases val with
    | gate empty match' step sub =>
      have q := h.descend sub ok.2.2 le_rfl (lo.trans_lt hi : t.tips < B)
        (L++L) (by rw [Context.fill_append]; rfl) (fun u => Picture.gate a L u) (by
          intro u top v s count cost
          refine ⟨by rw [Context.fill_append]; rfl,rfl,.gate empty (match'.trans top.symm)
            step v,⟨ok.1,ok.2.1,s⟩,?_⟩
          simp only [Less,mass,size,count] at cost ⊢
          omega)
      exact ⟨here,ih q (local_test q) q.live q.safe q.low q.high⟩
  | fork a op l r il ir =>
    rw [tips] at lo
    cases val with
    | fork mem left right vl vr =>
      have first (u : Picture Q N) : (Picture.fork a op u r).raw =
          Context.fill [⟨op,true,r.raw⟩] u.raw := rfl
      have second (u : Picture Q N) : (Picture.fork a op l u).raw =
          Context.fill [⟨op,false,l.raw⟩] u.raw := by
        rw [raw,Context.fill_cons,Context.fill_nil,Layer.fill]
        congr 1
        funext i
        cases i <;> rfl
      have q := h.descend vl ok.2.1 (by omega) hi _ (first l) (fun u => .fork a op u r) (by
        intro u top v s _ cost
        refine ⟨first u,rfl,.fork mem (by rw [top]; exact left) right v vr,
          ⟨ok.1,s,ok.2.2⟩,?_⟩
        simp only [Less,mass,size] at cost ⊢
        omega)
      have p := h.descend vr ok.2.2 (by omega) hi _ (second r) (fun u => .fork a op l u) (by
        intro u top v s _ cost
        refine ⟨second u,rfl,.fork mem left (by rw [top]; exact right) vl v,
          ⟨ok.1,ok.2.1,s⟩,?_⟩
        simp only [Less,mass,size] at cost ⊢
        omega)
      exact ⟨here,il q (local_test q) q.live q.safe q.low q.high,
        ir p (local_test p) p.live p.safe p.low p.high⟩

end Best
#print axioms Best.all
end KiwiLean.P25b.Surgery.Picture
