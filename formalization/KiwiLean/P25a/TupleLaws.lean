import KiwiLean.P25a.UniformCuts

/-! R407, PATCHES §4. The tuple instances of triviality and exclusion
used in the column argument. The exclusion input is stated separately
over each real entry of the other sequence. In the presence of
triviality this is equivalent to mutual indiscernibility. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {w v : ℕ}

abbrev TI (G : GroupOn α) {κ : Type} [LinearOrder κ]
    (J : κ → Fin w → α) (D : Finset α) := TupleRowIndiscernible G D J

def OverTuple (G : GroupOn α) {κ η : Type} [LinearOrder κ] [LinearOrder η]
    (I : κ → Fin w → α) (J : η → Fin v → α) :=
  ∀ i j, TI G I {J i j}

structure TupleLaws (G : GroupOn α) : Prop where
  trivial : ∀ {κ : Type} [LinearOrder κ] [NoMinOrder κ] [NoMaxOrder κ] [Nonempty κ]
    {w : ℕ} {I : κ → Fin w → α}, TI G I ∅ → ∀ D, (∀ y ∈ D, TI G I {y}) → TI G I D
  exclusion : ∀ {κ η : Type} [LinearOrder κ] [NoMinOrder κ] [NoMaxOrder κ] [Nonempty κ]
    [LinearOrder η] [NoMinOrder η] [NoMaxOrder η] [Nonempty η]
    {w v : ℕ} {I : κ → Fin w → α} {J : η → Fin v → α},
    TI G I ∅ → TI G J ∅ → OverTuple G I J → OverTuple G J I →
      ∀ y, TI G I {y} ∨ TI G J {y}

def single {κ : Type} (I : κ → α) (t : κ) (_ : Fin 1) := I t

theorem single_iff {κ : Type} [LinearOrder κ] {I : κ → α} {D : Finset α} :
    TI G (single I) D ↔ OrbitIndiscernibleOn G I Set.univ D := by
  constructor
  · intro h n p q _ _
    obtain ⟨g,fg,d⟩ := h n p q
    exact ⟨g,g.property,fg,fun i => d i 0⟩
  · intro h n p q
    obtain ⟨g,hg,fg,d⟩ := h n p q (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    exact ⟨⟨g,hg⟩,fg,fun i _ => d i⟩

theorem tuple_restrict {κ η : Type} [LinearOrder κ] [LinearOrder η] {I : κ → Fin w → α}
    {D : Finset α} (h : TI G I D) (d : η ↪o κ) : TI G (I ∘ d) D :=
  fun n p q => h n (p.trans d) (q.trans d)

theorem tuple_move {κ : Type} [LinearOrder κ] {I J : κ → Fin w → α} {y z : α}
    (h : TI G I {y}) (g : G) (gy : g.val y = z) (d : ∀ i j, g.val (I i j) = J i j) :
    TI G J {z} := by
  intro n p q
  obtain ⟨f,ff,e⟩ := h n p q
  refine ⟨g*f*g⁻¹,?_,?_⟩
  · intro a ha
    change g.val (f.val (g.val.symm a)) = a
    rw [mem_singleton.mp ha,← gy,g.val.symm_apply_apply,ff _ (mem_singleton_self _)]
  · intro i j
    change g.val (f.val (g.val.symm (J (p i) j))) = J (q i) j
    rw [← d,g.val.symm_apply_apply,e,d]

theorem tuple_shift {I : ℚ → Fin w → α} (h : TI G I ∅) (g : G) :
    TI G (fun i j => g.val (I i j)) ∅ := by
  intro n p q
  obtain ⟨f,_,e⟩ := h n p q
  refine ⟨g*f*g⁻¹,by simp,?_⟩
  intro i j
  change g.val (f.val (g.val.symm (g.val (I (p i) j)))) = g.val (I (q i) j)
  rw [g.val.symm_apply_apply,e]

namespace TupleLaws
variable (h : TupleLaws G)
include h

theorem opposite {I : ℚ → α} {J : ℚ → Fin w → α} (ind : TI G (single I) ∅)
    (a : OverTuple G (single I) J) (t : ℚ) (ok : TI G J {I t}) :
    OverTuple G J (single I) := by
  classical
  intro z _ n p q
  let L (e : Fin n ↪o ℚ) := univ.image (fun i : Fin n × Fin w => J (e i.1) i.2)
  let D := L p ∪ L q
  have all : TI G (single I) D := by
    apply h.trivial ind
    intro x hx
    rcases mem_union.mp hx with k|k
    · obtain ⟨i,_,rfl⟩ := mem_image.mp k
      exact a _ _
    obtain ⟨i,_,rfl⟩ := mem_image.mp k
    exact a _ _
  let pt (r : ℚ) : Fin 1 ↪o ℚ := OrderEmbedding.ofStrictMono (fun _ => r)
    (fun _ _ lt => (lt.ne (Subsingleton.elim _ _)).elim)
  obtain ⟨g,fg,d⟩ := all 1 (pt z) (pt t)
  obtain ⟨f,ff,m⟩ := ok n p q
  refine ⟨g⁻¹*f*g,?_,?_⟩
  · intro x hx
    rw [mem_singleton.mp hx]
    have eq : g.val (I z) = I t := d 0 0
    change g.val.symm (f.val (g.val (I z))) = I z
    rw [eq,ff _ (mem_singleton_self _),g.val.symm_apply_eq,eq]
  · intro i j
    have mem (e : Fin n ↪o ℚ) : J (e i) j ∈ L e :=
      mem_image_of_mem (fun a : Fin n × Fin w => J (e a.1) a.2) (mem_univ (i,j))
    change g.val.symm (f.val (g.val (J (p i) j))) = J (q i) j
    rw [fg _ (mem_union_left _ (mem p)),m,g.val.symm_apply_eq,
      fg _ (mem_union_right _ (mem q))]

theorem cross {I J : ℚ → α} {L R : ℚ → Fin w → α} (left : TI G (single I) ∅)
    (right : TI G (single J) ∅) (l : TI G L ∅) (r : TI G R ∅)
    (a : OverTuple G (single I) (single J)) (b : OverTuple G (single J) (single I))
    (cl : ∀ s j, ¬TI G (single I) {L s j}) (cr : ∀ s j, ¬TI G (single J) {R s j})
    (tl tr : ℚ) (ol : TI G L {J tl}) (oright : TI G R {I tr})
    {y : α} (bl : ¬TI G L {y}) (br : ¬TI G R {y}) : False := by
  have jl : OverTuple G (single J) L := fun s j =>
    (h.exclusion left right a b _).resolve_left (cl s j)
  have ir : OverTuple G (single I) R := fun s j =>
    (h.exclusion right left b a _).resolve_left (cr s j)
  have lr : OverTuple G L R := fun s j =>
    (h.exclusion right l jl (h.opposite right jl tl ol) _).resolve_left (cr s j)
  have rl : OverTuple G R L := fun s j =>
    (h.exclusion left r ir (h.opposite left ir tr oright) _).resolve_left (cl s j)
  exact br ((h.exclusion l r lr rl y).resolve_left bl)

end TupleLaws
#print axioms TupleLaws.cross
end KiwiLean.P25a
