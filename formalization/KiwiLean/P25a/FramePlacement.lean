import KiwiLean.P25a.MutualRows

/-! R407, PATCHES §4. A nonpersistent break can be avoided by omitting
one index, by the singleton profile theorem. Leave an extra slot on each
frame for this omission. The transport below moves any finite interior
list into one band, with an outer point moved into the opposite band. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α τ : Type*} {G : GroupOn α} {I : ℚ ↪ α} {y : α}
    {S : Set ℚ} {n : ℕ}

private theorem cut_exterior {I : ℚ → α} (x : α)
    (out : x ∉ PersistentPatch G I) (C : SplitProfile G I x) :
    OrbitIndiscernibleOn G I (C.L ∪ C.R) {x} := by
  classical
  change ¬∀ E : Finset ℚ, ¬ OrbitIndiscernibleOn G I (↑E : Set ℚ)ᶜ {x} at out
  push Not at out
  obtain ⟨E,hE⟩ := out
  by_cases left : C.L.Nonempty
  · by_cases right : C.R.Nonempty
    · obtain ⟨l,hl⟩ := left; obtain ⟨r,hr⟩ := right
      apply restore_cut_sequence I x (C.L ∪ C.R) C.L _ _ C.same E (hE.mono (fun _ hw => hw.2))
      · exact (Set.Iio_infinite l).mono (fun a ha => by have H := C.lower (le_of_lt ha) hl; exact ⟨Or.inl H,H⟩)
      · exact (Set.Ioi_infinite r).mono (fun a ha => by
          have H := C.upper (le_of_lt ha) hr; exact ⟨Or.inr H,fun HH => (Set.disjoint_left.mp C.separated) HH H⟩)
    · intro n p q hp hq; apply C.same _ _ _ hp hq
      have H (f : Fin n ↪o ℚ) (hf : ∀ t, f t ∈ C.L ∪ C.R) : leftCount C.L f = n := by
        have sub (a : ℚ) (ha : a ∈ indexBlock f) : a ∈ C.L := by
          obtain ⟨j,_,rfl⟩ := mem_map.mp ha; exact (hf j).resolve_right (fun HH => right ⟨_,HH⟩)
        rw [leftCount,filter_true_of_mem sub,indexBlock_card]
      rw [H p hp,H q hq]
  · intro n p q hp hq; apply C.same _ _ _ hp hq
    have H := Set.not_nonempty_iff_eq_empty.mp left; simp [leftCount,H]

theorem one_exception {I : ℚ → α}
    (cuts : OneCutProfiles G I) {x : α} (out : x ∉ PersistentPatch G I) :
    ∃ e : Option ℚ, OrbitIndiscernibleOn G I {j | some j ≠ e} {x} := by
  obtain ⟨C,e,he⟩ := cuts x
  exact ⟨e,(cut_exterior x out C).mono (fun j hj => he j hj)⟩

theorem avoiding (p : Fin (n+1) ↪o ℚ) (e : Option ℚ) :
    ∃ r : Fin n ↪o Fin (n+1), ∀ i, some (p (r i)) ≠ e := by
  classical
  by_cases h : ∃ t, some (p t) = e
  · obtain ⟨t,rfl⟩ := h
    exact ⟨t.succAboveOrderEmb,fun i he => t.succAbove_ne i (p.injective (Option.some.inj he))⟩
  exact ⟨Fin.castSuccOrderEmb,fun i he => h ⟨_,he⟩⟩

theorem transport_on [Fintype τ] (h : OrbitIndiscernibleOn G I S {y})
    (p q : τ → ℚ) (pin : ∀ i, p i ∈ S) (qin : ∀ i, q i ∈ S)
    (inj : Function.Injective p) (ord : ∀ i j, p i < p j → q i < q j) :
    ∃ g : G, g.val y = y ∧ ∀ i, g.val (I (p i)) = I (q i) := by
  let : LinearOrder τ := LinearOrder.lift' p inj
  let P : τ ↪o ℚ := .ofStrictMono p (fun _ _ lt => lt)
  let Q : τ ↪o ℚ := .ofStrictMono q (fun a b lt => ord a b lt)
  let e := Fintype.orderIsoFinOfCardEq τ rfl
  obtain ⟨g,hg,fg,d⟩ := h _ (e.toOrderEmbedding.trans P) (e.toOrderEmbedding.trans Q)
    (fun i => pin (e i)) (fun i => qin (e i))
  refine ⟨⟨g,hg⟩,fg _ (mem_singleton_self _),?_⟩
  intro i
  have H := d (e.symm i)
  change g (I (p (e (e.symm i))))=I (q (e (e.symm i))) at H
  simpa only [e.apply_symm_apply] using H

theorem transport_band (h : OrbitIndiscernibleOn G I S {y})
    (p q : Fin n ↪o ℚ) (z : ℚ) (sep : ∀ i j, p i < q j)
    (pin : ∀ i, p i ∈ S) (qin : ∀ i, q i ∈ S) (zin : z ∈ S)
    (r : ℚ ↪o ℚ) (u : ℚ) (rin : ∀ t, r t ∈ S) (uin : u ∈ S)
    (order : ((∀ i, z < p i ∧ z < q i) ∧ (∀ t, u < r t)) ∨
      ((∀ i, p i < z ∧ q i < z) ∧ (∀ t, r t < u))) :
    ∃ g : G, g.val y = y ∧ g.val (I z) = I u ∧
      (∀ i, g.val (I (p i)) = I (r (p i))) ∧ ∀ i, g.val (I (q i)) = I (r (q i)) := by
  let m := Sum.elim p q
  let a : Option (Fin n ⊕ Fin n) → ℚ := fun i => i.elim z m
  let b : Option (Fin n ⊕ Fin n) → ℚ := fun i => i.elim u (r ∘ m)
  have zcmp (i : Fin n ⊕ Fin n) :
      z < m i ∧ u < r (m i) ∨ m i < z ∧ r (m i) < u := by
    rcases order with ⟨l,d⟩|⟨l,d⟩
    · exact Or.inl ⟨by cases i with | inl t => exact (l t).1 | inr t => exact (l t).2,d _⟩
    · exact Or.inr ⟨by cases i with | inl t => exact (l t).1 | inr t => exact (l t).2,d _⟩
  have inj : Function.Injective m := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (p.injective e)
    · exact ((sep i j).ne e).elim
    · exact ((sep j i).ne e.symm).elim
    · exact congrArg Sum.inr (q.injective e)
  have ai : Function.Injective a := by
    rintro (_|i) (_|j) e
    · rfl
    · exact ((zcmp j).elim (fun k => k.1.ne e) (fun k => k.1.ne e.symm)).elim
    · exact ((zcmp i).elim (fun k => k.1.ne e.symm) (fun k => k.1.ne e)).elim
    · exact congrArg some (inj e)
  have ord : ∀ i j, a i < a j → b i < b j := by
    rintro (_|i) (_|j) lt
    · exact (lt_irrefl _ lt).elim
    · exact (zcmp j).elim And.right (fun k => (lt_asymm lt k.1).elim)
    · exact (zcmp i).elim (fun k => (lt_asymm lt k.1).elim) And.right
    · exact r.strictMono lt
  have ain : ∀ i, a i ∈ S := by
    rintro (_|i|j)
    · exact zin
    · exact pin i
    · exact qin j
  have bin : ∀ i, b i ∈ S := by
    rintro (_|i)
    · exact uin
    · exact rin _
  obtain ⟨g,fg,d⟩ := transport_on h a b ain bin ai ord
  exact ⟨g,fg,d none,fun i => d (some (.inl i)),fun i => d (some (.inr i))⟩

#print axioms transport_band
end KiwiLean.P25a
