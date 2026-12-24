import KiwiLean.R418.FibreTransport

/-!
# A quadratic grid of distinguishable points

Each of m columns has a point distinguishing it in the inner row.
Copy the row m times, moving the outer address but preserving these m
points. Four additional entries per row suffice to detect all column
addresses. This produces m² distinct cells at linear anchor cost.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset StronglyMinimalAction

variable {α : Type*} {G : Subgroup (Equiv.Perm α)}

def Grid (G : Subgroup (Equiv.Perm α)) (m : ℕ) : Prop :=
  ∃ (D : Finset α) (c : Fin m × Fin m → α), D.card ≤ 4 + m * 6 ∧
    ∀ g : G, Fixes G D g → ∀ i j, g.val (c i) = c j → i = j

theorem Tame.no_grids (H : Tame G) (all : ∀ m, Grid G m) : False := by
  classical
  apply H.low
  apply anchored_grids_liminf_top G 4 6
  intro m n room
  let _ := H.oligo n
  obtain ⟨D,c,bound,sep⟩ := all m
  have inj : Function.Injective c := fun _ _ e => sep 1 (fixes_one G _) _ _ e
  have card : (univ.image c).card = m^2 := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fin,sq]
  refine ⟨D.card,bound,?_⟩
  rw [← card]
  apply anchored_cell_orbit_count G D (univ.image c) (bound.trans room)
  intro g fg x hx y hy eq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact congrArg c (sep g fg i j eq)

variable [Countable α] [Infinite α] [DecidableEq α] {m : ℕ} {A B : Set α} {a : α}

theorem Tame.grid (H : Tame G) (left : Row G A) (right : Row G B)
    (ha : a ∈ A) (sub : B ⊆ fibre G A a)
    (P Q : Finset α) (cp : P.card = 4) (cq : Q.card = 4)
    (pa : (P : Set α) ⊆ A) (qb : (Q : Set α) ⊆ B)
    (e : Fin m ↪ B) (y : Fin m → α) (col : ∀ j, y j ∈ fibre G B (e j).val)
    (h : Fin m → G) (fix : ∀ i, Fixes G P (h i))
    (keep : ∀ i j, (h i).val (y j) = y j) (inside : ∀ i, (h i).val a ∈ A)
    (inj : Function.Injective fun i => (h i).val a) : Grid G m := by
  classical
  let addr : P ⊕ (Fin m × (Unit ⊕ Unit ⊕ Q)) → α :=
    Sum.elim Subtype.val fun t => Sum.elim (fun _ => (h t.1).val a)
      (Sum.elim (fun _ => y t.1) (fun q => (h t.1).val q.val)) t.2
  let D := univ.image addr
  let c (t : Fin m × Fin m) := (h t.1).val (e t.2).val
  have cap : D.card ≤ 4 + m*6 := by
    apply card_image_le.trans
    simp only [card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_unit,cp,cq]
    omega
  refine ⟨D,c,cap,?_⟩
  rintro g fg ⟨i,j⟩ ⟨k,l⟩ eq
  have named (t) : g.val (addr t) = addr t := fg _ (mem_image_of_mem _ (mem_univ _))
  have gp : Fixes G P g := fun t ht => named (.inl ⟨t,ht⟩)
  have gr (t) : g.val ((h t).val a) = (h t).val a := named (.inr (t,.inl ()))
  have gy (t) : g.val (y t) = y t := named (.inr (t,.inr (.inl ())))
  have gq (t) (r) (hr : r ∈ Q) : g.val ((h t).val r) = (h t).val r :=
    named (.inr (t,.inr (.inr ⟨r,hr⟩)))
  have row (r s) : c (r,s) ∈ fibre G A ((h r).val a) :=
    (H.move left P cp pa ha (h r) (fix r) (inside r) _).mpr (sub (e s).property)
  have mem := (H.move left P cp pa (inside i) g gp (by rw [gr]; exact inside _) _).mpr (row i j)
  rw [gr,eq] at mem
  have same := inj (H.unique left mem (row k l))
  subst k
  let u := (h i)⁻¹*g*(h i)
  have act (x : α) : u.val x = (h i).val.symm (g.val ((h i).val x)) := rfl
  have uq : Fixes G Q u := by
    intro t ht
    rw [act,gq i t ht,(h i).val.symm_apply_apply]
  have ue : u.val (e j).val = (e l).val := by
    change g.val ((h i).val (e j).val) = (h i).val (e l).val at eq
    rw [act,eq,(h i).val.symm_apply_apply]
  have uy : u.val (y j) = y j := by
    rw [act,keep,gy,(h i).val.symm_apply_eq,keep]
  have mem' := (H.move right Q cq qb (e j).property u uq (ue.symm ▸ (e l).property) _).mpr (col j)
  rw [ue,uy] at mem'
  have same' := e.injective (Subtype.ext (H.unique right (col j) mem'))
  rw [same']

#print axioms Tame.grid

end KiwiLean.R418.CanonicalLayers
