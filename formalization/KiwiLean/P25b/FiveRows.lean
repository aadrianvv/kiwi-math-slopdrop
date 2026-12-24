import KiwiLean.P25a.DenseEM
import KiwiLean.P25a.TupleIntervals

/-! R408 §5. In a long enough subsequence, any five rows exhibit the
following dichotomy over a singleton. The first pair can be matched
over the first of the second pair and the last row, or the second pair
can be matched over the second of the first pair and the last row. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α ι : Type*} {G : GroupOn α} {w : ℕ}

def Holds (G : GroupOn α) (x : α) (u v s t : ι → α) : Prop :=
  ∃ g ∈ G, g x = x ∧ (∀ i, g (u i) = v i) ∧ (∀ i, g (s i) = s i) ∧ ∀ i, g (t i) = t i

theorem Holds.pull {τ : Type*} {x : α} {u v s t : ι → α} {u' v' s' t' : τ → α}
    (a : G) (f : τ → ι) (eu : ∀ i, a.val (u' i) = u (f i)) (ev : ∀ i, a.val (v' i) = v (f i))
    (es : ∀ i, a.val (s' i) = s (f i)) (et : ∀ i, a.val (t' i) = t (f i))
    (h : Holds G (a.val x) u v s t) : Holds G x u' v' s' t' := by
  obtain ⟨g,hg,y,b,c,d⟩ := h
  refine ⟨a.val⁻¹*g*a.val,G.mul_mem (G.mul_mem (G.inv_mem a.property) hg) a.property,
    ?_,?_,?_,?_⟩
  · exact a.val.symm_apply_eq.mpr y
  · intro i
    exact a.val.symm_apply_eq.mpr ((congrArg g (eu i)).trans ((b _).trans (ev i).symm))
  · intro i
    exact a.val.symm_apply_eq.mpr ((congrArg g (es i)).trans ((c _).trans (es i).symm))
  · intro i
    exact a.val.symm_apply_eq.mpr ((congrArg g (et i)).trans ((d _).trans (et i).symm))

private theorem holds_interval (laws : TupleLaws G)
    {κ : Type} [LinearOrder κ] [NoMinOrder κ] [NoMaxOrder κ] [Nonempty κ]
    {I : κ → Fin w → α} {x : α} {s t : Fin w → α} (ind : TI G I ∅)
    (hx : TI G I {x}) (hs : ∀ i, TI G I {s i}) (ht : ∀ i, TI G I {t i}) (a b : κ) :
    Holds G x (I a) (I b) s t := by
  classical
  let D := insert x (univ.image s ∪ univ.image t)
  have all : TI G I D := by
    apply laws.trivial ind
    intro y hy
    rcases mem_insert.mp hy with rfl|u
    · exact hx
    rcases mem_union.mp u with v|v
    · obtain ⟨i,_,rfl⟩ := mem_image.mp v
      exact hs i
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact ht i
  let atOne (k : κ) : Fin 1 ↪o κ := .ofStrictMono (fun _ => k)
    (fun _ _ lt => (lt.ne (Subsingleton.elim _ _)).elim)
  obtain ⟨g,fg,move⟩ := all _ (atOne a) (atOne b)
  exact ⟨g.val,g.property,fg _ (mem_insert_self ..),move 0,
    fun i => fg _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem s (mem_univ i)))),
    fun i => fg _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem t (mem_univ i))))⟩

private theorem five_rat (laws : TupleLaws G) {I : ℚ → Fin w → α} (ind : TI G I ∅)
    {a b c d t : ℚ} (ab : a < b) (bc : b < c) (cd : c < d) (dt : d < t) (x : α) :
    Holds G x (I a) (I b) (I c) (I t) ∨ Holds G x (I c) (I d) (I b) (I t) := by
  obtain ⟨u,bu,uc⟩ := exists_between bc
  let L : Set.Iio u ↪o ℚ := OrderEmbedding.subtype _
  let R : Set.Ioo u t ↪o ℚ := OrderEmbedding.subtype _
  let : Nonempty (Set.Ioo u t) := ⟨⟨c,uc,cd.trans dt⟩⟩
  have over : OverTuple G (I ∘ L) (I ∘ R) :=
    fun i j => tuple_gap ind L (R i) j (.inl (fun k => k.property.trans i.property.1))
  have back : OverTuple G (I ∘ R) (I ∘ L) :=
    fun i j => tuple_gap ind R (L i) j (.inr (fun k => i.property.trans k.property.1))
  have l := tuple_restrict ind L
  have r := tuple_restrict ind R
  rcases laws.exclusion l r over back x with a'|b'
  · left
    exact holds_interval laws l a' (over ⟨c,uc,cd.trans dt⟩)
      (fun i => tuple_gap ind L t i (.inl (fun k => k.property.trans (uc.trans (cd.trans dt)))))
      ⟨a,ab.trans bu⟩ ⟨b,bu⟩
  right
  exact holds_interval laws r b' (back ⟨b,bu⟩)
    (fun i => tuple_gap ind R t i (.inl (fun k => k.property.2)))
    ⟨c,uc,cd.trans dt⟩ ⟨d,uc.trans cd,dt⟩

theorem five_rows [Infinite α] [Finite ι] (laws : TupleLaws G)
    (o : ∀ n, Finite (TupleOrbits G α n)) (R : ℕ → ι → α) (n : ℕ) :
    ∃ e : Fin n ↪o ℕ, ∀ {a b c d t}, a < b → b < c → c < d → d < t → ∀ x,
      Holds G x (R (e a)) (R (e b)) (R (e c)) (R (e t)) ∨
      Holds G x (R (e c)) (R (e d)) (R (e b)) (R (e t)) := by
  classical
  let w := Nat.card ι
  let p : ι ≃ Fin w := Finite.equivFin ι
  let P (m : ℕ) (v : Fin m → Fin w → α) :=
    ∃ (j : Fin m ↪o ℕ) (g : G), ∀ i k, g.val (R (j i) k) = v i (p k)
  have inv (m) (v v' : Fin m → Fin w → α) (g : G)
      (h : ∀ i k, g.val (v i k) = v' i k) (s : P m v) : P m v' := by
    obtain ⟨j,f,d⟩ := s
    exact ⟨j,g*f,fun i k => (congrArg g.val (d i k)).trans (h i _)⟩
  have pull (m k : ℕ) (v : Fin m → Fin w → α) (e : Fin k ↪o Fin m) (h : P m v) :
      P k (v ∘ e) := by
    obtain ⟨j,g,d⟩ := h
    exact ⟨e.trans j,g,fun i => d (e i)⟩
  have supply (m : ℕ) : ∃ v, P m v := by
    let j := (nonempty_orderEmbedding_of_finite_infinite (Fin m) ℕ).some
    exact ⟨fun i k => R (j i) (p.symm k),j,1,fun i k => congrArg (R (j i))
      (p.symm_apply_apply k).symm⟩
  obtain ⟨I,ind,copy⟩ := dense_em o w P inv pull supply
  let d := (nonempty_orderEmbedding_of_finite_infinite (Fin n) ℚ).some
  obtain ⟨e,g,hg⟩ := copy n d
  refine ⟨e,?_⟩
  intro i j k l t ij jk kl lt x
  exact (five_rat laws ind (d.strictMono ij) (d.strictMono jk) (d.strictMono kl)
    (d.strictMono lt) (g.val x)).imp
    (Holds.pull g p (hg i) (hg j) (hg k) (hg t))
    (Holds.pull g p (hg k) (hg l) (hg j) (hg t))

#print axioms five_rows
end KiwiLean.P25b
