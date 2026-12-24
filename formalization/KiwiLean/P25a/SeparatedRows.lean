import KiwiLean.P25a.DenseEM

/-! A finite obstruction from tuple-row triviality and exclusion. Every
parameter distinguishing a pair of rows on the right must not be forced
to break the left half separately. Four padded positions suffice for the
unordered-cell application. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {w n : ℕ}

def TupleIndOn (G : GroupOn α) (J : ℚ → Fin w → α) (S : Set ℚ) (D : Finset α) :=
  ∀ n (p q : Fin n ↪o ℚ), (∀ i, p i ∈ S) → (∀ i, q i ∈ S) →
    ∃ g : G, (∀ a ∈ D, g.val a = a) ∧ ∀ i j, g.val (J (p i) j) = J (q i) j

def TailLaw (G : GroupOn α) :=
  ∀ (w : ℕ) (J : ℚ → Fin w → α), TupleRowIndiscernible G ∅ J →
    ∀ (b : ℚ) (D : Finset α), (∀ y ∈ D, ¬TupleIndOn G J (Set.Iic b) {y}) →
      TupleIndOn G J (Set.Ioi b) D

def pad (i : Fin 4) : Fin 8 := ⟨i.val + 2,by omega⟩

def Conflict (G : GroupOn α) (v : Fin n → Fin w → α) : Prop :=
  ∀ e : Fin 8 ↪o Fin n, ∃ U : Finset α,
    ¬MatchOrbit G U (v (e 6)) (v (e 7)) ∧ ∀ y ∈ U, ∀ g : G, g.val y = y →
      (∀ i j, g.val (v (e (pad i)) j) = v (e (pad i)) j) →
      ¬∀ j, g.val (v (e 0) j) = v (e 1) j

theorem Conflict.translate {v v' : Fin n → Fin w → α} (g : G)
    (mv : ∀ i j, g.val (v i j) = v' i j) (c : Conflict G v) : Conflict G v' := by
  intro e
  obtain ⟨U,dist,bad⟩ := c e
  refine ⟨U.map g.val.toEmbedding,?_,?_⟩
  · rintro ⟨f,hf,fix,d⟩
    let r := g⁻¹ * (⟨f,hf⟩ : G) * g
    apply dist
    refine ⟨_,r.property,?_,?_⟩
    · intro a ha
      change g.val.symm (f (g.val a)) = a
      rw [fix (g.val a) (mem_map_of_mem g.val.toEmbedding ha),g.val.symm_apply_apply]
    · intro i
      change g.val.symm (f (g.val (v (e 6) i))) = v (e 7) i
      rw [mv,d,g.val.symm_apply_eq,mv]
  · intro y hy f fy fp fm
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    apply bad z hz (g⁻¹*f*g)
    · exact g.val.symm_apply_eq.mpr fy
    · intro i j
      change g.val.symm (f.val (g.val (v (e (pad i)) j))) = _
      rw [g.val.symm_apply_eq,mv,fp]
    · intro j
      change g.val.symm (f.val (g.val (v (e 0) j))) = _
      rw [g.val.symm_apply_eq,mv,mv,fm]

private def first : Fin 5 ↪o Fin 8 :=
  OrderEmbedding.ofStrictMono (fun i => ⟨if i.val = 0 then 0 else i.val+1,by split <;> omega⟩)
    (by intro i j lt; simp only [Fin.mk_lt_mk]; split_ifs <;> omega)

private def second : Fin 5 ↪o Fin 8 :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i.val+1,by omega⟩)
    (by intro i j lt; simp only [Fin.mk_lt_mk]; omega)

private def atPoint (q : ℚ) : Fin 1 ↪o ℚ :=
  OrderEmbedding.ofStrictMono (fun _ => q)
    (fun _ _ h => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) h).elim)

theorem TailLaw.bounded [Infinite α] (law : TailLaw G)
    (o : ∀ n, Finite (TupleOrbits G α n)) (w : ℕ) :
    ∃ n : ℕ, ∀ v : Fin n → Fin w → α, ¬Conflict G v := by
  classical
  by_contra! no
  obtain ⟨J,ind,all⟩ := dense_em o w (fun _ v => Conflict G v)
    (fun _ _ _ => Conflict.translate)
    (fun _ _ _ e h f => h (f.trans e)) no
  let e := (nonempty_orderEmbedding_of_finite_infinite (Fin 8) ℚ).some
  obtain ⟨U,bad,test⟩ := all 8 e (OrderEmbedding.ofStrictMono id strictMono_id)
  have tail : TupleIndOn G J (Set.Ioi (e 5)) U := by
    apply law w J ind
    intro y hy good
    have l (i : Fin 5) : e (first i) ≤ e 5 := e.monotone (by revert i; decide)
    have r (i : Fin 5) : e (second i) ≤ e 5 := e.monotone (by revert i; decide)
    obtain ⟨g,fg,d⟩ := good 5 (first.trans e) (second.trans e) l r
    apply test y hy g (fg _ (mem_singleton_self _))
    · intro i j
      have a : first i.succ = pad i := by revert i; decide
      have b : second i.succ = pad i := by revert i; decide
      have m : g.val (J (e (first i.succ)) j) = J (e (second i.succ)) j := d i.succ j
      rw [a,b] at m
      exact m
    · exact d 0
  obtain ⟨g,hg,d⟩ := tail 1 (atPoint (e 6)) (atPoint (e 7))
    (fun _ => e.strictMono (show (5 : Fin 8) < 6 by decide))
    (fun _ => e.strictMono (show (5 : Fin 8) < 7 by decide))
  exact bad ⟨g,g.property,hg,d 0⟩

#print axioms TailLaw.bounded
end KiwiLean.P25a
