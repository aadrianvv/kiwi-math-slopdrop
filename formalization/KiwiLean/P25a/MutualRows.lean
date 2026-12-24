import KiwiLean.P25a.UniformOrder

/-! R407, PATCHES §4. If one row is indiscernible over another, a
single point of the first over which the second remains indiscernible
suffices to obtain mutual indiscernibility. Two crosswise copies then
give a contradiction to exclusion. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I J L R : ℚ ↪ α}

def Over (G : GroupOn α) (I J : ℚ ↪ α) :=
  ∀ y : ℚ, OrbitIndiscernibleOn G I Set.univ {J y}

theorem over_one (seq : Carrier G I) {d : ℚ ↪o ℚ} {t : ℚ}
    (outside : (∀ s, d s < t) ∨ ∀ s, t < d s) :
    OrbitIndiscernibleOn G (I ∘ d) Set.univ {I t} := by
  classical
  rcases outside with h|h
  · have off : ∀ x ∈ ({I t} : Finset α), ∃ z ∉ Set.Iio t, I z = x :=
      fun _ hx => ⟨t,lt_irrefl t,(mem_singleton.mp hx).symm⟩
    have ind := convex_gap_indiscernible seq.1 Set.ordConnected_Iio off
    rw [empty_union] at ind
    exact fun n p q _ _ => ind n (p.trans d) (q.trans d) (fun i => h (p i)) (fun i => h (q i))
  · have off : ∀ x ∈ ({I t} : Finset α), ∃ z ∉ Set.Ioi t, I z = x :=
      fun _ hx => ⟨t,lt_irrefl t,(mem_singleton.mp hx).symm⟩
    have ind := convex_gap_indiscernible seq.1 Set.ordConnected_Ioi off
    rw [empty_union] at ind
    exact fun n p q _ _ => ind n (p.trans d) (q.trans d) (fun i => h (p i)) (fun i => h (q i))

theorem endless_rat : Endless (Set.univ : Set ℚ) := by
  refine ⟨Set.univ_nonempty,fun x _ => ?_⟩
  obtain ⟨a,ha⟩ := exists_lt x
  obtain ⟨b,hb⟩ := exists_gt x
  exact ⟨⟨a,Set.mem_univ _,ha⟩,⟨b,Set.mem_univ _,hb⟩⟩

namespace SequenceLaws
variable (h : SequenceLaws G)
include h

theorem over_set (seq : Carrier G I) (a : Over G I J) :
    IndiscOverSet G I Set.univ (J '' Set.univ) := by
  intro D sub
  apply h.trivial seq _ endless_rat D
  intro y hy
  obtain ⟨z,_,rfl⟩ := sub hy
  exact a z

theorem opposite (seq : Carrier G I) (a : Over G I J)
    (t : ℚ) (ok : OrbitIndiscernibleOn G J Set.univ {I t}) : Over G J I := by
  classical
  intro s n p q hp hq
  let D := univ.image (J ∘ p) ∪ univ.image (J ∘ q)
  have sub : (↑D : Set α) ⊆ J '' Set.univ := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨p i,Set.mem_univ _,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨q i,Set.mem_univ _,rfl⟩
  let pt (r : ℚ) : Fin 1 ↪o ℚ := OrderEmbedding.ofStrictMono (fun _ => r)
    (fun _ _ lt => (lt.ne (Subsingleton.elim _ _)).elim)
  obtain ⟨g,hg,fg,d⟩ := h.over_set seq a D sub 1 (pt s) (pt t)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  obtain ⟨f,hf,ff,m⟩ := ok n p q hp hq
  refine ⟨g⁻¹*f*g,G.mul_mem (G.mul_mem (G.inv_mem hg) hf) hg,?_,?_⟩
  · intro y hy
    rw [mem_singleton.mp hy]
    have eq : g (I s) = I t := d 0
    change g.symm (f (g (I s))) = I s
    rw [eq,ff _ (mem_singleton_self _),g.symm_apply_eq,eq]
  · intro i
    change g.symm (f (g ((J ∘ p) i))) = (J ∘ q) i
    rw [fg _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),m,g.symm_apply_eq,
      fg _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))]

theorem exclude (left : Carrier G I) (right : Carrier G J) (a : Over G I J) (b : Over G J I)
    {y : α} (bad : ¬OrbitIndiscernibleOn G I Set.univ {y}) :
    OrbitIndiscernibleOn G J Set.univ {y} :=
  (h.exclusion left right _ _ endless_rat endless_rat (h.over_set left a)
    (h.over_set right b) y).resolve_left bad

theorem cross (left : Carrier G I) (right : Carrier G J) (l : Carrier G L) (r : Carrier G R)
    (a : Over G I J) (b : Over G J I)
    (cl : ∀ s, ¬OrbitIndiscernibleOn G I Set.univ {L s})
    (cr : ∀ s, ¬OrbitIndiscernibleOn G J Set.univ {R s})
    (tl tr : ℚ) (ol : OrbitIndiscernibleOn G L Set.univ {J tl})
    (oright : OrbitIndiscernibleOn G R Set.univ {I tr})
    {y : α} (bl : ¬OrbitIndiscernibleOn G L Set.univ {y})
    (br : ¬OrbitIndiscernibleOn G R Set.univ {y}) : False := by
  have jl : Over G J L := fun s => h.exclude left right a b (cl s)
  have ir : Over G I R := fun s => h.exclude right left b a (cr s)
  have lr : Over G L R := fun s => h.exclude right l jl (h.opposite right jl tl ol) (cr s)
  have rl : Over G R L := fun s => h.exclude left r ir (h.opposite left ir tr oright) (cl s)
  exact br (h.exclude l r lr rl bl)

end SequenceLaws

#print axioms SequenceLaws.cross
end KiwiLean.P25a
