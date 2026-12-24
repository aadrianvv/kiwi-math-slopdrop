import KiwiLean.P25a.FrameBreak

/-! R407, PATCHES §4. The uniform frame theorem for persistent patches.
One spare point at each end allows the sequence to have one exceptional
index outside its persistent patch. No assertion identifying persistent
and arbitrary breaks is required here. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {n : ℕ}

private theorem bands (e : Option ℚ) :
    ∃ r s : ℚ ↪o ℚ, (∀ t, some (r t) ≠ e) ∧ (∀ t, some (s t) ≠ e) ∧
      ∀ i j, r i < s j := by
  let a := e.getD 0
  let f := (Order.iso_of_countable_dense ℚ (Set.Iio a)).some
  let g := (Order.iso_of_countable_dense ℚ (Set.Ioi a)).some
  let r : ℚ ↪o ℚ := f.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let s : ℚ ↪o ℚ := g.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have l (t) : r t < a := (f t).property
  have h (t) : a < s t := (g t).property
  have off (x : ℚ) (ne : x ≠ a) : some x ≠ e := by
    intro eq
    apply ne
    simp [a,← eq]
  exact ⟨r,s,fun t => off _ (l t).ne,fun t => off _ (h t).ne.symm,
    fun i j => (l i).trans (h j)⟩

private theorem moved_break {L : ℚ ↪ α} (g : G) {z : α}
    (h : z ∈ PersistentPatch G L) :
    ¬OrbitIndiscernibleOn G (g.val ∘ L) Set.univ {g.val z} := by
  have m : g.val z ∈ PersistentPatch G (L.trans g.val.toEmbedding) := by
    rw [← persistent_image L g.val g.property]
    exact ⟨z,h,rfl⟩
  exact fun good => m ∅ (good.mono (Set.subset_univ _))

theorem SequenceLaws.shared (H : SequenceLaws G) (order : ∀ I, Carrier G I → Test G I n)
    {I J : ℚ ↪ α} (seq : Carrier G I) (src : Carrier G J)
    (d : ℚ ↪o ℚ) (p q p' q' : Fin (n+4) ↪o ℚ)
    (sep0 : ∀ i j, p i < q j) (lo : ∀ i t, p' i < d t) (hi : ∀ i t, d t < q' i)
    (g : Equiv.Perm α) (hg : g ∈ G)
    (gp : ∀ i, g (J (p' i)) = I (p i)) (gq : ∀ i, g (J (q' i)) = I (q i))
    (y : α) (hy : y ∈ PersistentPatch G (J ∘ d)) : g y ∈ PersistentPatch G I := by
  classical
  by_contra outside
  obtain ⟨e,good⟩ := one_exception (H.cut seq) outside
  obtain ⟨r,s,rin,sin,rs⟩ := bands e
  obtain ⟨l,hl⟩ := avoiding p e
  obtain ⟨t,ht⟩ := avoiding q e
  let P := (Fin.succOrderEmb (n+2)).trans (l.trans p)
  let Q := (Fin.castSuccOrderEmb (n := n+2)).trans (t.trans q)
  let a := p (l 0)
  let b := q (t (Fin.last (n+2)))
  let P' := (Fin.succOrderEmb (n+2)).trans (l.trans p')
  let Q' := (Fin.castSuccOrderEmb (n := n+2)).trans (t.trans q')
  let a' := p' (l 0)
  let b' := q' (t (Fin.last (n+2)))
  have lp (i : Fin (n+2)) (z) : P' i < d z := lo _ _
  have hq (i : Fin (n+2)) (z) : d z < Q' i := hi _ _
  have sep (i j) : P i < Q j := sep0 _ _
  have pin (i : Fin (n+2)) : some (P i) ≠ e := hl i.succ
  have qin (i : Fin (n+2)) : some (Q i) ≠ e := ht i.castSucc
  have left (i : Fin (n+2)) : a < P i ∧ a < Q i := by
    have lt : a < P i := p.strictMono (l.strictMono (Fin.succ_pos i))
    exact ⟨lt,lt.trans (sep i i)⟩
  have right (i : Fin (n+2)) : P i < b ∧ Q i < b := by
    have lt : Q i < b := q.strictMono (t.strictMono (Fin.castSucc_lt_last i))
    exact ⟨(sep i i).trans lt,lt⟩
  obtain ⟨u,uy,ub,up,uq⟩ := transport_band good P Q b sep pin qin (ht _) r (s 0)
    rin (sin 0) (Or.inr ⟨right,fun i => rs i 0⟩)
  obtain ⟨v,vy,va,vp,vq⟩ := transport_band good P Q a sep pin qin (hl _) s (r 0)
    sin (rin 0) (Or.inl ⟨left,fun j => rs 0 j⟩)
  let f : G := ⟨g,hg⟩
  have gl (w : G) (i : Fin (n+2)) : (w*f).val (J (P' i)) = w.val (I (P i)) :=
    congrArg w.val (gp _)
  have gr (w : G) (i : Fin (n+2)) : (w*f).val (J (Q' i)) = w.val (I (Q i)) :=
    congrArg w.val (gq _)
  have bl := moved_break (L := d.toEmbedding.trans J) (u*f) hy
  have br := moved_break (L := d.toEmbedding.trans J) (v*f) hy
  change ¬OrbitIndiscernibleOn G _ Set.univ {u.val (g y)} at bl
  change ¬OrbitIndiscernibleOn G _ Set.univ {v.val (g y)} at br
  rw [uy] at bl
  rw [vy] at br
  apply H.cross (seq.subrow r) (seq.subrow s) ((src.shift (u*f)).subrow d)
    ((src.shift (v*f)).subrow d) _ _ _ _ 0 0 _ _ bl br
  · exact fun z => over_one seq (d := r) (t := s z) (Or.inl (fun i => rs i z))
  · exact fun z => over_one seq (d := s) (t := r z) (Or.inr (fun j => rs z j))
  · exact subrow_break order src P' Q' d r lp hq P Q sep (u*f)
      (fun i => (gl u i).trans (up i)) (fun i => (gr u i).trans (uq i))
  · exact subrow_break order src P' Q' d s lp hq P Q sep (v*f)
      (fun i => (gl v i).trans (vp i)) (fun i => (gr v i).trans (vq i))
  · have eq : (u*f).val (J b') = I (s 0) := (congrArg u.val (gq _)).trans ub
    change OrbitIndiscernibleOn G _ Set.univ {I (s 0)}
    rw [← eq]
    exact over_one (src.shift (u*f)) (d := d) (t := b') (Or.inl (fun _ => hi _ _))
  · have eq : (v*f).val (J a') = I (r 0) := (congrArg v.val (gp _)).trans va
    change OrbitIndiscernibleOn G _ Set.univ {I (r 0)}
    rw [← eq]
    exact over_one (src.shift (v*f)) (d := d) (t := a') (Or.inr (fun _ => lo _ _))

theorem SequenceLaws.frame (H : SequenceLaws G) (order : ∀ I, Carrier G I → Test G I n) :
    Framing G (n+4) := by
  intro I seq d p q lo hi g hg gp gq y hy
  exact H.shared order seq seq d p q p q (fun i j => (lo i 0).trans (hi j 0)) lo hi g hg gp gq y hy

theorem growth_of_uniform_patches [Infinite α] [Countable α] [DecidableEq α]
    (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n))
    (rows : RowLaws G) (tail : TailLaw G) (seq : SequenceLaws G)
    (bound : UniformPatches G) : AtMostExponential G := by
  obtain ⟨n,h⟩ := rows.uniform_order o
  exact growth_of_carrier_patches cl o rows tail seq bound ⟨_,seq.frame h⟩

#print axioms SequenceLaws.frame
#print axioms growth_of_uniform_patches
end KiwiLean.P25a
