import KiwiLean.P25a.LimitPairs

/-! R407, PATCHES §4. Use disjoint slots for the two frames. A single
second-column point between the retained frames belongs to both
transported central patches. This suffices without equality of patches. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I Y : ℚ ↪ α} {n : ℕ}

private theorem placed {m : ℕ} (T : Finset ℚ) (e : Fin T.card ↪o ℚ)
    (p : Fin m ↪o ℚ) (hp : ∀ i, p i ∈ T) :
    ∃ r : Fin m ↪o ℚ, (∀ i, r i = e ((T.orderIsoOfFin rfl).symm ⟨p i,hp i⟩)) ∧
      ∀ i, T.orderEmbOfFin rfl ((T.orderIsoOfFin rfl).symm ⟨p i,hp i⟩) = p i := by
  let f : Fin m ↪o ↥T := OrderEmbedding.ofStrictMono (fun i => ⟨p i,hp i⟩)
    (fun _ _ lt => p.strictMono lt)
  refine ⟨(f.trans (T.orderIsoOfFin rfl).symm.toOrderEmbedding).trans e,fun _ => rfl,?_⟩
  exact fun i => congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply (f i))

theorem LimitPair.common (h : LimitPair G I Y) (laws : SequenceLaws G)
    (order : ∀ I, Carrier G I → Test G I n)
    (r s : ℚ ↪o ℚ) (p q : Fin (n+4) ↪o ℚ) (a b : ℚ) (ab : a < b)
    (rp : ∀ i, r (p i) < a) (sp : ∀ i, s (p i) < a)
    (rq : ∀ i, b < r (q i)) (sq : ∀ i, b < s (q i)) :
    (PersistentPatch G (I ∘ r) ∩ PersistentPatch G (Y ∘ s)).Nonempty := by
  classical
  let U (f : ℚ ↪o ℚ) (t : Fin (n+4) ↪o ℚ) := univ.image (f ∘ t)
  let T := insert a (insert b ((U r p ∪ U s p) ∪ (U r q ∪ U s q)))
  have rp' (i) : r (p i) ∈ T := mem_insert_of_mem (mem_insert_of_mem
    (mem_union_left _ (mem_union_left _ (mem_image_of_mem (r ∘ p) (mem_univ i)))))
  have sp' (i) : s (p i) ∈ T := mem_insert_of_mem (mem_insert_of_mem
    (mem_union_left _ (mem_union_right _ (mem_image_of_mem (s ∘ p) (mem_univ i)))))
  have rq' (i) : r (q i) ∈ T := mem_insert_of_mem (mem_insert_of_mem
    (mem_union_right _ (mem_union_left _ (mem_image_of_mem (r ∘ q) (mem_univ i)))))
  have sq' (i) : s (q i) ∈ T := mem_insert_of_mem (mem_insert_of_mem
    (mem_union_right _ (mem_union_right _ (mem_image_of_mem (s ∘ q) (mem_univ i)))))
  obtain ⟨J,Z,e,c,ex,ey⟩ := h.retained T.card (T.orderEmbOfFin rfl)
  let f : ↥T ↪o ℚ := (T.orderIsoOfFin rfl).symm.toOrderEmbedding.trans e
  let x : T := ⟨a,mem_insert_self ..⟩
  let y : T := ⟨b,mem_insert_of_mem (mem_insert_self ..)⟩
  let : Nonempty (Set.Ioo (f x) (f y)) := by
    obtain ⟨z,hz,hz'⟩ := exists_between (f.strictMono (show x < y from ab))
    exact ⟨⟨z,hz,hz'⟩⟩
  let d' := (Order.iso_of_countable_dense ℚ (Set.Ioo (f x) (f y))).some
  let d : ℚ ↪o ℚ := d'.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have dx (t) : f x < d t := (d' t).property.1
  have dy (t) : d t < f y := (d' t).property.2
  obtain ⟨P,hP,eqP⟩ := placed T e (p.trans r) rp'
  obtain ⟨Q,hQ,eqQ⟩ := placed T e (q.trans r) rq'
  obtain ⟨P',hP',eqP'⟩ := placed T e (p.trans s) sp'
  obtain ⟨Q',hQ',eqQ'⟩ := placed T e (q.trans s) sq'
  have sep (i j) : p i < q j :=
    r.lt_iff_lt.mp (((rp i).trans ab).trans (rq j))
  have inJ : Z (d 0) ∈ PersistentPatch G (J ∘ d) := by
    obtain ⟨_,tr⟩ := c.test
    exact (Tracks.transport (1 : G) rfl d (fun _ => rfl) (tr (d 0))).persistent
  have inZ : Z (d 0) ∈ PersistentPatch G (Z ∘ d) := (c.right.subrow d).own 0
  refine ⟨Z (d 0),?_,?_⟩
  · apply laws.shared order (h.left.subrow r) c.left d p q P Q sep _ _ 1 G.one_mem _ _ _ inJ
    · intro i t
      rw [hP]
      exact lt_trans (f.strictMono (show (⟨r (p i),rp' i⟩ : T) < x from rp i)) (dx t)
    · intro i t
      rw [hQ]
      exact lt_trans (dy t) (f.strictMono (show y < (⟨r (q i),rq' i⟩ : T) from rq i))
    · intro i
      rw [hP]
      exact (ex _).symm.trans (congrArg I (eqP i))
    · intro i
      rw [hQ]
      exact (ex _).symm.trans (congrArg I (eqQ i))
  · apply laws.shared order (h.right.subrow s) c.right d p q P' Q' sep _ _ 1 G.one_mem _ _ _ inZ
    · intro i t
      rw [hP']
      exact lt_trans (f.strictMono (show (⟨s (p i),sp' i⟩ : T) < x from sp i)) (dx t)
    · intro i t
      rw [hQ']
      exact lt_trans (dy t) (f.strictMono (show y < (⟨s (q i),sq' i⟩ : T) from sq i))
    · intro i
      rw [hP']
      exact (ey _).symm.trans (congrArg Y (eqP' i))
    · intro i
      rw [hQ']
      exact (ey _).symm.trans (congrArg Y (eqQ' i))

#print axioms LimitPair.common
end KiwiLean.P25a
