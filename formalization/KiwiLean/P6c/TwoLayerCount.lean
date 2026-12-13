import KiwiLean.P6a.OrderCount
import KiwiLean.P6c.LayerCompression
import Mathlib.Order.Interval.Finset.Nat

/-! Exact order-polynomial fibers for a two-layer family. This reuses the
P6a normalization of linear-extension counts and handles arbitrary
neighborhoods, before any nesting or extremality hypothesis. -/
namespace KiwiLean.P6c
open Finset Filter Topology
noncomputable section

variable {A B : Type}

def LayerLE (N : B → Finset A) : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl a' => a = a'
  | .inl a, .inr b => a ∈ N b
  | .inr _, .inl _ => False
  | .inr b, .inr b' => b = b'

@[instance_reducible] def layerOrder (N : B → Finset A) : PartialOrder (A ⊕ B) where
  le := LayerLE N
  le_refl := by intro x; cases x <;> rfl
  le_trans := by
    rintro (a | b) (a' | b') (a'' | b'') <;> simp_all [LayerLE]
    intro h rfl
    exact h
  le_antisymm := by
    rintro (a | b) (a' | b') <;> simp [LayerLE]
    all_goals intro h _; exact h

def lowerLabelMax (N : B → Finset A) {k : ℕ} (f : A → Fin (k+1)) (b : B) : ℕ :=
  (N b).sup (fun a ↦ (f a).val)

theorem lowerLabelMax_le (N : B → Finset A) {k : ℕ} (f : A → Fin (k+1)) (b : B) :
    lowerLabelMax N f b ≤ k :=
  Finset.sup_le fun a _ ↦ Nat.le_of_lt_succ (f a).isLt

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Every upper-layer vertex can be labeled independently once the
lower-layer labels are fixed, starting at its largest lower neighbor. -/
theorem two_layer_orders_count (N : B → Finset A) (k : ℕ) :
    letI := layerOrder N
    (KiwiLean.P6a.orders (A ⊕ B) k).card =
      ∑ f : A → Fin (k+1), ∏ b : B, (k+1-lowerLabelMax N f b) := by
  classical
  let _ : PartialOrder (A ⊕ B) := layerOrder N
  let S := KiwiLean.P6a.orders (A ⊕ B) k
  let Shape (f : A → Fin (k+1)) (b : B) := Finset.Icc (lowerLabelMax N f b) k
  have monotone_labels (g : A ⊕ B → ℕ) :
      Monotone g ↔ ∀ b : B, ∀ a ∈ N b, g (.inl a) ≤ g (.inr b) := by
    constructor
    · intro hg b a ha
      exact hg (show LayerLE N (.inl a) (.inr b) from ha)
    · intro hg
      rintro (a | b) (a' | b') h
      · change a=a' at h
        rw [h]
      · exact hg b' a (show a ∈ N b' from h)
      · exact False.elim (show False from h)
      · change b=b' at h
        rw [h]
  let low (g : S) (a : A) : Fin (k+1) :=
    ⟨g.val (.inl a),Nat.lt_succ_of_le ((KiwiLean.P6a.mem_orders.mp g.property).2 _)⟩
  let eqv : S ≃ (Σ f : A → Fin (k+1), (b : B) → (Shape f b : Type)) :=
    { toFun := fun g ↦ ⟨low g,fun b ↦ ⟨g.val (.inr b),by
        apply Finset.mem_Icc.mpr
        have hg := KiwiLean.P6a.mem_orders.mp g.property
        exact ⟨Finset.sup_le fun a ha ↦ (monotone_labels _).mp hg.1 b a ha,hg.2 _⟩⟩⟩
      invFun := fun p ↦ ⟨Sum.elim (fun a ↦ (p.1 a).val) (fun b ↦ (p.2 b).val),by
        apply KiwiLean.P6a.mem_orders.mpr
        refine ⟨(monotone_labels _).mpr ?_,?_⟩
        · intro b a ha
          exact (Finset.le_sup ha).trans (Finset.mem_Icc.mp (p.2 b).property).1
        · rintro (a | b)
          · exact Nat.le_of_lt_succ (p.1 a).isLt
          · exact (Finset.mem_Icc.mp (p.2 b).property).2⟩
      left_inv := by
        intro g
        apply Subtype.ext
        funext x
        cases x <;> rfl
      right_inv := by
        rintro ⟨f,g⟩
        rfl }
  change S.card = _
  rw [← Fintype.card_coe]
  calc
    _ = Fintype.card (Σ f : A → Fin (k+1), (b : B) → (Shape f b : Type)) :=
      Fintype.card_congr eqv
    _ = _ := by
      rw [Fintype.card_sigma]
      apply sum_congr rfl
      intro f _
      rw [Fintype.card_pi]
      apply prod_congr rfl
      intro b _
      rw [Fintype.card_coe,Nat.card_Icc]

/-- This exact finite fiber formula computes the normalized number of
actual linear extensions in the refinement limit. -/
theorem two_layer_extension_limit (N : B → Finset A) :
    letI := layerOrder N
    Tendsto (fun k : ℕ =>
        ((∑ f : A → Fin (k+1), ∏ b : B, (k+1-lowerLabelMax N f b) : ℕ):ℝ) /
          (k:ℝ)^(Fintype.card (A ⊕ B))) atTop
      (𝓝 ((KiwiLean.P6a.extensions (A ⊕ B):ℝ)/(Fintype.card (A ⊕ B)).factorial)) := by
  let _ : PartialOrder (A ⊕ B) := layerOrder N
  apply (KiwiLean.P6a.orders_limit (A ⊕ B)).congr'
  exact Eventually.of_forall fun k ↦ by
    have H := two_layer_orders_count N k
    simp only [H]

/-- The extension count of the actual two-layer order, in the same
rank-label convention as P6a. -/
def layerExtensionCount (N : B → Finset A) : ℕ :=
  @KiwiLean.P6a.extensions (A ⊕ B) inferInstance inferInstance (layerOrder N)

theorem layer_extension_count_le_of_fiber_le (F G : B → Finset A)
    (h : ∀ cap w, fiberSize F cap w ≤ fiberSize G cap w) :
    layerExtensionCount F ≤ layerExtensionCount G := by
  let n := Fintype.card (A ⊕ B)
  have he (N : B → Finset A) :
      Tendsto (fun k : ℕ =>
        ((∑ f : A → Fin (k+1), fiberSize N (k+1) (fun a ↦ (f a).val) : ℕ):ℝ) /
          (k:ℝ)^n) atTop (𝓝 ((layerExtensionCount N:ℝ)/n.factorial)) :=
    two_layer_extension_limit N
  have H := le_of_tendsto_of_tendsto' (he F) (he G) (fun k ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (sum_le_sum
      (fun f _ ↦ h (k+1) (fun a ↦ (f a).val)))) (by positivity))
  exact_mod_cast (div_le_div_iff_of_pos_right
    (by exact_mod_cast Nat.factorial_pos n : (0:ℝ) < n.factorial)).mp H

/-- Some nested neighborhood family preserves the lower degrees and
has at least as many actual linear extensions. -/
theorem exists_nested_dominating_extensions (F : B → Finset A) :
    ∃ G : B → Finset A,
      (∀ a, layerDegree G a = layerDegree F a) ∧
      (∀ b c, G b ⊆ G c ∨ G c ⊆ G b) ∧
      layerExtensionCount F ≤ layerExtensionCount G := by
  obtain ⟨G,hdeg,hn,hfib⟩ := exists_nested_dominating_fibers F
  exact ⟨G,hdeg,hn,layer_extension_count_le_of_fiber_le F G hfib⟩

#print axioms exists_nested_dominating_extensions
#print axioms two_layer_extension_limit
end
end KiwiLean.P6c
