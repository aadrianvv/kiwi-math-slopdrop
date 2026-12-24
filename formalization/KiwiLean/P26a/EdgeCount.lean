module

public import KiwiLean.P26a.SphereRigidity

public section

/-!
# Counting edges from infinitesimal rigidity

Use one equation for each two-element face. Translations and the strict
upper triangle of a skew matrix give at most (m+1 choose 2) independent
trivial motions. This upper bound suffices even for placements that do
not span the ambient affine space.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

open RigidityMatrix Module

variable {V : Type*} {m : ℕ}

abbrev Edges (Δ : Complex V) := {e : Finset V // Δ.face e ∧ e.card = 2}

@[expose] noncomputable def Complex.edgeCount (Δ : Complex V) := Nat.card (Edges Δ)

private abbrev Free (m : ℕ) := Fin m ⊕ {e : Fin m × Fin m // e.1 < e.2}

private theorem free_card (m : ℕ) : Fintype.card (Free m) = (m+1).choose 2 := by
  rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
    Nat.choose_succ_succ, Nat.choose_one_right]

private noncomputable def insertUpper (m : ℕ) :
    (Free m → ℝ) →ₗ[ℝ] (Parameters m → ℝ) where
  toFun c x := match x.2 with
    | none => c (.inl x.1)
    | some j => if h : x.1 < j then c (.inr ⟨(x.1,j), h⟩) else 0
  map_add' c d := by
    funext x
    obtain ⟨i, _|j⟩ := x
    · rfl
    · by_cases h : i < j <;> simp [h]
  map_smul' r c := by
    funext x
    obtain ⟨i, _|j⟩ := x
    · rfl
    · by_cases h : i < j <;> simp [h]

private theorem trivial_rank (p : V → Fin m → ℝ) [Fintype V] :
    finrank ℝ (trivialMap p).range ≤ (m+1).choose 2 := by
  let T := (trivialMap p).comp (insertUpper m)
  have incl : (trivialMap p).range ≤ T.range := by
    rintro _ ⟨c, rfl⟩
    let a : Free m → ℝ := Sum.elim (fun i => c (i, none))
      (fun e => c (e.val.1, some e.val.2) - c (e.val.2, some e.val.1))
    refine ⟨a, ?_⟩
    funext x
    obtain ⟨v,i⟩ := x
    change c (i,none) + (∑ j, (insertUpper m a (i, some j) - insertUpper m a (j, some i)) *
      p v j) = c (i,none) + ∑ j, (c (i,some j) - c (j,some i)) * p v j
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [insertUpper, h, h.not_gt, a]
    · simp
    · simp [insertUpper, h, h.not_gt, a]
  have bound := (Submodule.finrank_mono incl).trans T.finrank_range_le
  rwa [finrank_fintype_fun_eq_card, free_card] at bound

variable [DecidableEq V] {Δ : Complex V}

private theorem same_pair {v w a b : V} (ne : v ≠ w)
    (eq : ({v,w} : Finset V) = {a,b}) : (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
  have hv : v ∈ ({a,b} : Finset V) := eq ▸ Finset.mem_insert_self _ _
  have hw : w ∈ ({a,b} : Finset V) := by rw [← eq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

/-- Each unoriented edge contributes one scalar equation. -/
theorem edge_bound_of_rigid [Fintype V] {p : V → Fin m → ℝ} (rigid : Rigid Δ.Edge p) :
    m * Fintype.card V ≤ Δ.edgeCount + (m+1).choose 2 := by
  classical
  choose a b ne eq using fun e : Edges Δ => Finset.card_eq_two.mp e.property.2
  let f (e : Edges Δ) : Slots Δ.Edge :=
    ⟨(a e, b e), Or.inr ⟨ne e, by rw [← eq]; exact e.property.1⟩⟩
  let A : (V × Fin m → ℝ) →ₗ[ℝ] (Edges Δ → ℝ) :=
    LinearMap.pi fun e => (LinearMap.proj (f e)).comp (strain Δ.Edge p)
  have incl : A.ker ≤ (trivialMap p).range := by
    apply le_trans _ (exact_of_rigid rigid)
    intro x hx
    apply (mem_ker x).mpr
    intro v w edge
    let e : Edges Δ := ⟨{v,w}, edge.2, Finset.card_pair edge.1⟩
    let u (v : V) (i : Fin m) := x (v,i)
    have h : dotProduct (p (a e) - p (b e)) (u (a e) - u (b e)) = 0 :=
      congrFun (LinearMap.mem_ker.mp hx) e
    change dotProduct (p v - p w) (u v - u w) = 0
    rcases same_pair edge.1 (eq e) with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · rw [hv, hw]; exact h
    · rw [hv, hw, ← neg_sub (p (a e)), ← neg_sub (u (a e)), neg_dotProduct,
        dotProduct_neg, h, neg_zero, neg_zero]
  have rank := A.finrank_range_add_finrank_ker
  have first := A.range.finrank_le
  have second := (Submodule.finrank_mono incl).trans (trivial_rank p)
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, mul_comm] at rank
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at first
  exact rank.ge.trans (Nat.add_le_add first second)

#print axioms edge_bound_of_rigid

end KiwiLean.P26a.FaceRing
