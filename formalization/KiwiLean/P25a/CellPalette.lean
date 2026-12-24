import KiwiLean.P25a.SeparatedRows

/-! R407 §6 via the reverse direction. A distinguished exterior tuple
family over the cell gives a conflict by moving the marker, holding all
data fixed. Four pads test every contact, even contacts originally
witnessed by much longer lists. This avoids any uniform arity assumption
and does not require the column lemma for unordered rows. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {A : Set α} {a : α} {w n : ℕ}

theorem RowLaws.conflict (H : RowLaws G) (row : Row G A) (ha : a ∈ A)
    (D : Finset α) (hd : ∀ t ∈ D, t ∈ fibre G A a)
    (f : Fin n → PatchTuples (fibre G A a)ᶜ w)
    (sep : ∀ i j, i ≠ j → ¬MatchOrbit G D (f i).val (f j).val) :
    ∃ v : Fin n → Fin (w+1) → α, Conflict G v := by
  classical
  let T := univ.biUnion (fun i => univ.map (f i).val)
  have inT (i : Fin n) (j : Fin w) : (f i).val j ∈ T :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_map_of_mem _ (mem_univ j)⟩
  have off (y : α) (hy : y ∈ T) : y ∉ fibre G A a := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact (f i).property j
  let L := {b | Fresh G A T b} \ {a}
  let : Infinite L := ((H.fresh row T).sdiff (Set.finite_singleton _)).to_subtype
  let t : Fin n ↪ α := Fin.valEmbedding.trans
    ((Infinite.natEmbedding L).trans (Function.Embedding.subtype (· ∈ L)))
  have ht (i : Fin n) : Fresh G A T (t i) ∧ t i ≠ a :=
    (Infinite.natEmbedding L i.val).property
  let v (i : Fin n) : Fin (w+1) → α := Fin.cases (t i) (f i).val
  refine ⟨v,?_⟩
  intro e
  let ps : Fin 4 ↪ α := (⟨pad,by
    intro i j h
    have eq := congrArg Fin.val h
    simp [pad] at eq
    exact Fin.ext eq⟩ : Fin 4 ↪ Fin 8).trans (e.toEmbedding.trans t)
  let S := univ.map ps
  have size : S.card = 4 := by simp [S]
  have sub : (↑S : Set α) ⊆ A := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact (ht (e (pad i))).1.1
  have avoid : ∀ z ∈ T ∪ S, z ∉ fibre G A a ∧ z ∉ fibre G A (t (e 0)) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact ⟨off z h,(ht _).1.2 z h⟩
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact ⟨H.internal row (ht (e (pad i))).1.1 (ht _).2,
      H.internal row (ht (e (pad i))).1.1 (fun eq => (show pad i ≠ 0 by intro h; have := congrArg Fin.val h; simp [pad] at this)
        (e.injective (t.injective eq)))⟩
  obtain ⟨g,fg,ga,_⟩ := H.free row ha (ht (e 0)).1.1 _ avoid
  have data (i : Fin n) (j : Fin w) : g.val ((f i).val j) = (f i).val j :=
    fg _ (mem_union_left _ (inT i j))
  have pads : Fixes G S g := fun z hz => fg z (mem_union_right _ hz)
  refine ⟨D.map g.val.toEmbedding,?_,?_⟩
  · rintro ⟨r,hr,fix,d⟩
    apply sep (e 6) (e 7) (e.injective.ne (by decide))
    refine ⟨_,(g⁻¹*(⟨r,hr⟩ : G)*g).property,?_,?_⟩
    · intro z hz
      exact g.val.symm_apply_eq.mpr (fix (g.val z) (mem_map_of_mem g.val.toEmbedding hz))
    · intro j
      apply g.val.symm_apply_eq.mpr
      change r (g.val ((f (e 6)).val j)) = g.val ((f (e 7)).val j)
      rw [data,data]
      exact d j.succ
  · intro y hy r ry rp rm
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    have contact : g.val z ∈ fibre G A (t (e 0)) := by
      simpa only [ga] using (H.move row S size sub ha g pads
        (ga.symm ▸ (ht (e 0)).1.1) z).mpr (hd z hz)
    have fixed : Fixes G S r := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := mem_map.mp hq
      exact rp i 0
    have moved : r.val (t (e 0)) = t (e 1) := rm 0
    have k := (H.move row S size sub (ht (e 0)).1.1 r fixed
      (moved.symm ▸ (ht (e 1)).1.1) _).mpr contact
    change r.val (g.val z) = g.val z at ry
    rw [moved,ry] at k
    exact (show (0 : Fin 8) ≠ 1 by decide) (e.injective (t.injective (H.unique row contact k)))

theorem RowLaws.exterior_palette [Infinite α] (H : RowLaws G) (law : TailLaw G)
    (o : ∀ n, Finite (TupleOrbits G α n)) (w : ℕ) :
    ∃ k, ∀ {A : Set α} {a : α}, Row G A → a ∈ A → PatchBound G (fibre G A a)ᶜ w k := by
  classical
  obtain ⟨k,bound⟩ := law.bounded o (w+1)
  refine ⟨k,?_⟩
  intro A a row ha D hd f
  by_contra! no
  obtain ⟨v,hv⟩ := H.conflict row ha D (fun z hz => not_not.mp (hd z hz))
    (fun i : Fin k => f i.castSucc) (fun i j ne => no _ _ (Fin.castSucc_injective _ |>.ne ne))
  exact bound v hv

theorem Supported.finite {X : Set α} (o : Supported G X) : ExteriorFinite G X := by
  intro n
  let : Finite (Quotient (orbit (support G X) X (Fin n))) := Oligo.finite o _
  apply finite_of_code _ (Quotient.mk (orbit (support G X) X (Fin n)))
  rintro x y e _ ⟨D,hD,rfl⟩
  obtain ⟨g,hg,d⟩ := Quotient.exact e
  exact ⟨g,⟨hg.1,fun t ht => hg.2 t (hD t ht)⟩,d⟩

theorem RowLaws.cell [Infinite α] [Countable α] (H : RowLaws G) (law : TailLaw G)
    (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n)) (row : Row G A) (ha : a ∈ A) :
    Supported G (fibre G A a) := by
  classical
  have fin : ExteriorFinite G (fibre G A a)ᶜ := by
    apply exterior_of_bounds
    intro w
    obtain ⟨k,bound⟩ := H.exterior_palette law o w
    exact ⟨k,bound row ha⟩
  obtain ⟨S,sub,size⟩ := row.large.exists_subset_card_eq 4
  have s := (H.named row ha size sub).compl
  simpa only [compl_compl] using (fin.supported cl s).compl cl (oligo_univ o) s

theorem RowLaws.cut [Infinite α] [Countable α] [DecidableEq α] (H : RowLaws G)
    (law : TailLaw G) (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n)) (row : Row G A)
    {W : Finset α} {m : ℕ} (hm : 5 ≤ m) (large : 6 ≤ (side W A).card) : CanCut G m W :=
  row_cut H cl (oligo_univ o) row (fun _ ha => (H.cell law cl o row ha).finite) hm large

#print axioms RowLaws.exterior_palette
#print axioms RowLaws.cell
#print axioms RowLaws.cut
end KiwiLean.P25a
