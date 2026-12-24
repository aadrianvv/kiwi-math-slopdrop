import KiwiLean.P25a.TupleSwitches

/-! R407. Flatten pairs of consecutive blocks of real tuples. Distinct
active blocks would give separated word changes over a common marker.
The resulting real table can use the existing extraction to integer
indiscernibles from R418/MarkerFamilyExtraction. -/

namespace KiwiLean.P25a.NoPairCoding
open Finset KiwiLean.R418 KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {κ : Type} [LinearOrder κ]
    {G : GroupOn α} {F D : Finset α} {w k n : ℕ} {I : κ → Fin w → α}

private abbrev Slot (k w : ℕ) := Fin 2 × Fin k × Fin w

private noncomputable def pair (n : ℕ) : (Fin n ×ₗ Fin 2) ≃o Fin (n*2) :=
  (Fintype.orderIsoFinOfCardEq (Fin n ×ₗ Fin 2) (by simp)).symm

private noncomputable def slab (E : (Fin (n*2) ×ₗ Fin k) ↪o κ) (i : Fin n) (s : Fin 2) :
    Fin k ↪o κ := .ofStrictMono (fun t => E (toLex (pair n (toLex (i,s)),t)))
      (fun _ _ lt => E.strictMono (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,lt⟩)))

private theorem less (E : (Fin (n*2) ×ₗ Fin k) ↪o κ) (i j : Fin n) (s t : Fin 2)
    (h : i < j ∨ i = j ∧ s < t) (x y : Fin k) : slab E i s x < slab E j t y :=
  E.strictMono (Prod.Lex.toLex_lt_toLex.mpr (.inl
    ((pair n).strictMono (Prod.Lex.toLex_lt_toLex.mpr h))))

private noncomputable def part (v : Fin (Fintype.card (Slot k w)) → α)
    (s : Fin 2) (t : Fin k) (j : Fin w) : α := v (Fintype.equivFin (Slot k w) (s,t,j))

private noncomputable def blocks (E : (Fin (n*2) ×ₗ Fin k) ↪o κ)
    (J : κ → Fin w → α) (i : Fin n) (t : Fin (Fintype.card (Slot k w))) :=
  let v := (Fintype.equivFin (Slot k w)).symm t
  J (slab E i v.1 v.2.1) v.2.2

private theorem read (E : (Fin (n*2) ×ₗ Fin k) ↪o κ) (J : κ → Fin w → α)
    (i : Fin n) (s : Fin 2) :
    part (k := k) (w := w) (blocks E J i) s = J ∘ slab E i s := by
  ext t j
  simp [blocks,part]

private theorem blocks_ti (E : (Fin (n*2) ×ₗ Fin k) ↪o κ) (ind : TI G I D) :
    TI G (blocks E I) D := by
  intro m p q
  let lift (u : Fin m ↪o Fin n) : ((Fin m ×ₗ Fin 2) ×ₗ Fin k) ↪o κ :=
    .ofStrictMono (fun a =>
      slab E (u (ofLex (ofLex a).1).1) (ofLex (ofLex a).1).2 (ofLex a).2) (by
        intro a b lt
        rcases Prod.Lex.lt_iff.mp lt with lt|⟨he,lt⟩
        · exact less E _ _ _ _ ((Prod.Lex.lt_iff.mp lt).imp (fun h => u.strictMono h)
            (fun h => ⟨congrArg u h.1,h.2⟩)) _ _
        · dsimp only
          rw [he]
          exact (slab E _ _).strictMono lt)
  obtain ⟨g,fg,move⟩ := finite_ti ind (lift p) (lift q)
  refine ⟨g,fg,fun i t => ?_⟩
  let v := (Fintype.equivFin (Slot k w)).symm t
  exact congrFun (move (toLex (toLex (i,v.1),v.2.1))) v.2.2

theorem finite_markers [Infinite α] [DecidableEq α] [NoMinOrder κ] [NoMaxOrder κ] [Nonempty κ]
    (h : NoPairCoding G Set.univ) (oligo : ∀ n, Finite (TupleOrbits G α n)) (b c : α)
    (ib : TI G I (insert b F)) (ic : TI G I (insert c F))
    (bad : ¬ TI G I (insert b (insert c F))) :
    ∃ (l : ℕ) (T : TableTest G F l), ∀ n, ∃ (r : Fin n → Fin l → α) (t : Fin n → α),
      MarkerTable G F c T r t := by
  classical
  obtain ⟨A⟩ := switches b c bad
  let k := A.width
  let side := part (α := α) (k := k) (w := w)
  let T : TableTest G F (Fintype.card (Slot k w)) :=
    ⟨fun r x y => ¬(A.test (side r 0) x y ↔ A.test (side r 1) x y),
      fun g fg r x y => not_congr (iff_congr (A.invariant g fg (side r 0) x y)
        (A.invariant g fg (side r 1) x y))⟩
  refine ⟨_,T,fun n => ?_⟩
  let E := (nonempty_orderEmbedding_of_finite_infinite (Fin (n*2) ×ₗ Fin k) κ).some
  let special (j : Fin n) := pair n (toLex (j,0))
  choose src mark using (fun j : Fin n => A.positions (n*2) (special j))
  choose g fg mv using fun j => finite_ti ic (src j) E
  let tag (j : Fin n) := (g j).val b
  let J (j : Fin n) (i : κ) := (g j).val ∘ I i
  have fix (j) : Fixes G F (g j) := fun x hx => fg j x (mem_insert_of_mem hx)
  have ind (j) : TI G (J j) (insert (tag j) F) := tuple_test_invariance _ (fix j) ib
  let r := blocks E I
  have hold (i j : Fin n) (s : Fin 2) : side (r i) s = J j ∘ slab (src j) i s := by
    rw [show side (r i) s = I ∘ slab E i s from read E I i s]
    exact funext fun t => (mv j (toLex (pair n (toLex (i,s)),t))).symm
  have probe (i j : Fin n) (s : Fin 2) :
      A.test (side (r i) s) (tag j) c ↔ pair n (toLex (i,s)) = special j := by
    have H := A.invariant (g j) (fix j) (I ∘ slab (src j) i s) b c
    rw [fg j _ (mem_insert_self _ _)] at H
    rw [hold i j s]
    exact H.trans (mark j _)
  refine ⟨r,tag,?_,?_,?_⟩
  · intro j
    have eq : r = blocks (src j) (J j) := by
      ext i t
      let v := (Fintype.equivFin (Slot k w)).symm t
      exact congrFun (mv j (toLex (pair n (toLex (i,v.1)),v.2.1))).symm v.2.2
    rw [eq]
    exact blocks_ti _ (ind j)
  · intro i j
    change (¬(A.test (side (r i) 0) (tag j) c ↔ A.test (side (r i) 1) (tag j) c)) ↔ i = j
    rw [probe,probe]
    have zero : pair n (toLex (i,0)) = special j ↔ i = j :=
      ⟨fun eq => congrArg (fun z => (ofLex z).1) ((pair n).injective eq),
        fun eq => eq ▸ rfl⟩
    have one : pair n (toLex (i,1)) ≠ special j := fun eq =>
      (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun z => (ofLex z).2) ((pair n).injective eq))
    tauto
  · intro y j i l hi hl
    have deny (u : Fin n) (on : T.val (r u) (tag j) y) :
        ¬ ∃ f : G, Fixes G (insert (tag j) F) f ∧ f.val y = y ∧
          ∀ t, f.val ∘ J j (slab (src j) u 0 t) = J j (slab (src j) u 1 t) := by
      rintro ⟨f,ff,fy,move⟩
      apply on
      have eq := A.invariant f (fun x hx => ff x (mem_insert_of_mem hx))
        (J j ∘ slab (src j) u 0) (tag j) y
      have m : (fun t => f.val ∘ (J j ∘ slab (src j) u 0) t) =
          J j ∘ slab (src j) u 1 := funext move
      rw [m,ff _ (mem_insert_self _ _),fy] at eq
      rw [hold u j 0,hold u j 1]
      exact eq.symm
    have sep (u v : Fin n) (lt : u < v) (hu : T.val (r u) (tag j) y)
        (hv : T.val (r v) (tag j) y) : False :=
      (h.separated oligo (ind j) y (slab (src j) u 0) (slab (src j) u 1)
        (slab (src j) v 0) (slab (src j) v 1)
        (fun t => less _ _ _ _ _ (.inr ⟨rfl,by decide⟩) t t)
        (fun t => less _ _ _ _ _ (.inr ⟨rfl,by decide⟩) t t)
        (less _ _ _ _ _ (.inl lt))).elim (deny _ hu) (deny _ hv)
    exact le_antisymm (le_of_not_gt fun lt => sep _ _ lt hl hi)
      (le_of_not_gt fun lt => sep _ _ lt hi hl)

#print axioms finite_markers
end KiwiLean.P25a.NoPairCoding
