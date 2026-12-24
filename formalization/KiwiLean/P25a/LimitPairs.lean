import KiwiLean.P25a.PairedExtraction

/-! A diagonal limit of paired carriers with increasing least crossing
arity. Every finite sublist still occurs on an actual pair with a genuine
crossing. The limit's second column no longer detects the first column
away from the paired position. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I Y : ℚ ↪ α} {n m k : ℕ}

theorem PairAt.shift (h : PairAt G n I Y) (le : m ≤ n) (g : G) :
    PairAt G m (I.trans g.val.toEmbedding) (Y.trans g.val.toEmbedding) := by
  let e : ℚ ↪o ℚ := OrderEmbedding.ofStrictMono id strictMono_id
  refine ⟨h.left.shift g,h.right.shift g,?_,?_,?_⟩
  · intro l p q
    obtain ⟨f,s,t⟩ := h.paired l p q
    refine ⟨g*f*g⁻¹,?_,?_⟩
    · intro i
      change g.val (f.val (g.val.symm (g.val (I (p i))))) = g.val (I (q i))
      rw [g.val.symm_apply_apply,s]
    · intro i
      change g.val (f.val (g.val.symm (g.val (Y (p i))))) = g.val (Y (q i))
      rw [g.val.symm_apply_apply,t]
  · intro i l hl
    have quiet : Quiet G (I.trans g.val.toEmbedding) ((Y.trans g.val.toEmbedding) i)
        {j | j ≠ i} n := (h.quiet i).transport g rfl e (fun _ => rfl) (fun _ ne => ne)
    exact quiet l (hl.trans le)
  · obtain ⟨r,hr⟩ := h.test
    exact ⟨r,fun i => Tracks.transport g rfl e (fun _ => rfl) (hr i)⟩

def Occurs (G : GroupOn α) (n : ℕ) (x y : Fin n → α) :=
  ∃ (I Y : ℚ ↪ α) (p : Fin n ↪o ℚ), PairAt G n I Y ∧
    (∀ i, x i = I (p i)) ∧ ∀ i, y i = Y (p i)

structure LimitPair (G : GroupOn α) (I Y : ℚ ↪ α) : Prop where
  left : Carrier G I
  right : Carrier G Y
  paired : Paired G I Y
  quiet : ∀ i, OrbitIndiscernibleOn G I {j | j ≠ i} {Y i}
  retained : ∀ n (e : Fin n ↪o ℚ), Occurs G n (I ∘ e) (Y ∘ e)

theorem limit_pair [Infinite α] (laws : RowLaws G) (o : ∀ n, Finite (TupleOrbits G α n))
    (no : ∀ k, ¬ShortCuts G k) : ∃ I Y, LimitPair G I Y := by
  classical
  let P (n : ℕ) (v : Fin n → Fin 2 → α) := Occurs G n (fun i => v i 0) (fun i => v i 1)
  have inv (n) (v w) (g : G) (d : ∀ i j, g.val (v i j) = w i j) (h : P n v) :
      P n w := by
    obtain ⟨I,Y,p,c,b,f⟩ := h
    exact ⟨_,_,p,c.shift le_rfl g,fun i => (d i 0).symm.trans (congrArg g.val (b i)),
      fun i => (d i 1).symm.trans (congrArg g.val (f i))⟩
  have pull (n m) (v) (e : Fin m ↪o Fin n) (h : P n v) : P m (v ∘ e) := by
    obtain ⟨I,Y,p,c,b,f⟩ := h
    have le : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
    exact ⟨_,_,e.trans p,c.shift le 1,fun i => b (e i),fun i => f (e i)⟩
  have possible (n) : ∃ v, P n v := by
    obtain ⟨I,Y,c⟩ := pair_at laws o (no n)
    let e := (nonempty_orderEmbedding_of_finite_infinite (Fin n) ℚ).some
    exact ⟨fun i j => if j = 0 then I (e i) else Y (e i),I,Y,e,c,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨v,ind,all⟩ := dense_em o 2 P inv pull possible
  let m (i : ℚ) := v i 0
  let t (i : ℚ) := v i 1
  have p : Paired G m t := by
    intro n e f
    obtain ⟨g,_,d⟩ := ind n e f
    exact ⟨g,fun i => d i 0,fun i => d i 1⟩
  have q (k : ℕ) (a : ℚ) : Quiet G m (t a) {j | j ≠ a} k := by
    apply quiet_all
    intro n kn e i
    obtain ⟨I,Y,b,c,s,f⟩ := all n e
    have h : Quiet G (m ∘ e) (t (e i)) {j | j ≠ i} n :=
      (c.quiet (b i)).transport (1 : G) (f i).symm b (fun j => (s j).symm)
        (fun _ ne => b.injective.ne ne)
    exact fun r le => h r (le.trans kn)
  obtain ⟨I,ei,ci⟩ := carrier_of_lists laws p.ind (by
    intro n e
    obtain ⟨I,Y,b,c,s,_⟩ := all n e
    exact ⟨I,b,c.left,s⟩)
  obtain ⟨Y,ey,cy⟩ := carrier_of_lists laws p.swap.ind (by
    intro n e
    obtain ⟨I,Y,b,c,_,f⟩ := all n e
    exact ⟨Y,b,c.right,f⟩)
  refine ⟨I,Y,ci,cy,?_,?_,?_⟩
  · rwa [ei,ey]
  · rw [ei,ey]
    exact fun a k => q k a k le_rfl
  · rw [ei,ey]
    exact all

#print axioms limit_pair
end KiwiLean.P25a
