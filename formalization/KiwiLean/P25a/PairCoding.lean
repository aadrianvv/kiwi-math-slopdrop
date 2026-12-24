import KiwiLean.P25a.RowCriteria
import KiwiLean.R418.MarkerFamilyExtraction

/-! R407. The obstruction used below is exact coding of arbitrary
finite squares by one invariant relation with two finite anchor tuples
and a single object variable. Keep track of which sort is allowed in
this last variable when passing to an auxiliary tuple action. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {Y : Set α}

def NoPairCoding (G : GroupOn α) (Y : Set α) : Prop :=
  ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (D : Finset α)
    (T : (σ → α) → (τ → α) → α → Prop),
    (∀ g : G, Fixes G D g → ∀ u v z, T (g.val ∘ u) (g.val ∘ v) (g.val z) ↔ T u v z) →
    (∀ m : ℕ, ∃ (L : Fin m → σ → α) (R : Fin m → τ → α) (C : Fin m × Fin m → α),
      (∀ z, C z ∈ Y) ∧ ∀ i j z, T (L i) (R j) (C z) ↔ z = (i,j)) → False

/-- Two distinct initial coordinates tag a tuple. Equal initial
coordinates tag one element. This represents every auxiliary-sort
anchor, including a tuple of length zero. -/
theorem NoPairCoding.lift [Infinite α] (h : NoPairCoding G Set.univ)
    (F : Finset α) (w : ℕ) :
    NoPairCoding (pointTupleAction G F w) (Set.range Sum.inl) := by
  classical
  intro σ τ _ _ D T inv grids
  let β := PointTupleSort α w
  let ρ := Bool ⊕ Fin w
  let read (p : ρ → α) : β := if p (.inl true) = p (.inl false) then .inl (p (.inl true))
    else .inr (p ∘ Sum.inr)
  obtain ⟨a,b,ab⟩ := exists_pair_ne α
  let enc : β → ρ → α := Sum.elim (fun x _ => x) (fun u =>
    Sum.elim (fun s => if s then a else b) u)
  have read_enc (x : β) : read (enc x) = x := by
    rcases x with x|u
    · simp [read,enc]
    · simp [read,enc,ab,Function.comp_def]
  have move (g : G) (p : ρ → α) :
      read (g.val ∘ p) = pointTuplePerm w g.val (read p) := by
    simp only [read,Function.comp_apply,Equiv.apply_eq_iff_eq]
    split <;> rfl
  let E := F ∪ univ.image (fun i : D × ρ => enc i.1.val i.2)
  let unpack {δ : Type} (p : δ × ρ → α) (j : δ) := read (fun u => p (j,u))
  let test (p : σ × ρ → α) (q : τ × ρ → α) (z : α) := T (unpack p) (unpack q) (.inl z)
  apply h E test
  · intro g fg p q z
    let s : pointTupleAction G F w := ⟨pointTuplePerm w g.val,⟨g.val,
      ⟨g.property,fun x hx => fg x (mem_union_left _ hx)⟩,rfl⟩⟩
    have fs : Fixes _ D s := by
      intro x hx
      have fix : g.val ∘ enc x = enc x := funext (fun t => fg _ (mem_union_right _
        (mem_image_of_mem (fun i : D × ρ => enc i.1.val i.2) (mem_univ (⟨x,hx⟩,t)))))
      have eq := move g (enc x)
      rw [fix,read_enc] at eq
      exact eq.symm
    have apply_move {δ : Type} (r : δ × ρ → α) : unpack (g.val ∘ r) = s.val ∘ unpack r :=
      funext (fun j => move g (fun u => r (j,u)))
    simp only [test,apply_move]
    exact inv s fs (unpack p) (unpack q) (.inl z)
  · intro m
    obtain ⟨L,R,C,real,ok⟩ := grids m
    choose z hz using real
    let pack {δ : Type} (r : δ → β) (i : δ × ρ) := enc (r i.1) i.2
    have eq {δ : Type} (r : δ → β) : unpack (pack r) = r := funext (fun i => read_enc _)
    refine ⟨pack ∘ L,pack ∘ R,z,fun _ => Set.mem_univ _,?_⟩
    intro i j k
    simp only [test,Function.comp_apply,eq,hz,ok]

#print axioms NoPairCoding.lift
end KiwiLean.P25a
