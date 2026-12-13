import KiwiLean.P6c.TwoLayerCount

/-! Reflected weak-label fibers for arbitrarily oriented stars on two blocks. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {A B V : Type} [DecidableEq A]

def reflectedSize [Fintype B] (N : B → Finset A) (D : Finset A) (Q : ℕ) (w : A → ℕ) : ℕ :=
  ∏ b, (Q - (N b ∩ D).sup w - (N b \ D).sup w)

theorem split_label_sup (S D : Finset A) (w : A → ℕ) :
    S.sup w = max ((S ∩ D).sup w) ((S \ D).sup w) := by
  have h : (S ∩ D) ∪ (S \ D) = S := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  calc
    _ = ((S ∩ D) ∪ (S \ D)).sup w := congrArg (fun T : Finset A ↦ T.sup w) h.symm
    _ = _ := Finset.sup_union

theorem reflectedSize_le [Fintype B] (N : B → Finset A) (D : Finset A) (Q : ℕ) (w : A → ℕ) :
    reflectedSize N D Q w ≤ fiberSize N Q w := by
  unfold reflectedSize fiberSize
  apply Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
  intro b _
  rw [split_label_sup (N b) D w]
  omega

variable [Fintype A] [Fintype B] [Fintype V] [DecidableEq V] [PartialOrder V]

/-- The ceiling and floor of each leaf are computed after reversing the
labels of precisely the upper centers. Additional comparisons are allowed. -/
theorem reflected_orders_le (e : (A ⊕ B) ≃ V) (N : B → Finset A) (D : Finset A)
    (hL : ∀ b, ∀ a ∈ N b, a ∈ D → e (.inl a) ≤ e (.inr b))
    (hU : ∀ b, ∀ a ∈ N b, a ∉ D → e (.inr b) ≤ e (.inl a)) (k : ℕ) :
    (KiwiLean.P6a.orders V k).card ≤
      ∑ f : A → Fin (k+1), reflectedSize N D (k+1) (fun a ↦ (f a).val) := by
  classical
  let S := KiwiLean.P6a.orders V k
  let L (f : A → Fin (k+1)) (b : B) := (N b ∩ D).sup (fun a ↦ (f a).val)
  let U (f : A → Fin (k+1)) (b : B) := (N b \ D).sup (fun a ↦ (f a).val)
  let shape (f : A → Fin (k+1)) (b : B) := Finset.Icc (L f b) (k-U f b)
  have bounded (g : ↥S) (v : V) : g.val v ≤ k := (KiwiLean.P6a.mem_orders.mp g.property).2 v
  let low (g : ↥S) (a : A) : Fin (k+1) :=
    ⟨if a ∈ D then g.val (e (.inl a)) else k - g.val (e (.inl a)),by
      split
      · exact Nat.lt_succ_of_le (bounded g _)
      · exact Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  have fit (g : ↥S) (b : B) : g.val (e (.inr b)) ∈ shape (low g) b := by
    have hm := (KiwiLean.P6a.mem_orders.mp g.property).1
    apply Finset.mem_Icc.mpr
    constructor
    · apply Finset.sup_le
      intro a ha
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ha
      simpa only [low,ite_eq_left h₂] using hm (hL b a h₁ h₂)
    · have h : U (low g) b ≤ k - g.val (e (.inr b)) := by
        apply Finset.sup_le
        intro a ha
        obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp ha
        simpa only [low,ite_eq_right h₂] using Nat.sub_le_sub_left (hm (hU b a h₁ h₂)) k
      have hb := bounded g (e (.inr b))
      omega
  let encode : ↥S → (Σ f : A → Fin (k+1), (b : B) → ↥(shape f b)) :=
    fun g ↦ ⟨low g,fun b ↦ ⟨g.val (e (.inr b)),fit g b⟩⟩
  have hinj : Function.Injective encode := by
    intro g g' h
    apply Subtype.ext
    funext v
    obtain ⟨a | b,rfl⟩ := e.surjective v
    · have hh : low g a = low g' a := congrArg (fun p ↦ p.1 a) h
      have hv := congrArg Fin.val hh
      have h₁ := bounded g (e (.inl a))
      have h₂ := bounded g' (e (.inl a))
      by_cases ha : a ∈ D
      · simpa only [low,ite_eq_left ha] using hv
      · simp only [low,ite_eq_right ha] at hv
        omega
    · exact congrArg (fun p ↦ (p.2 b).val) h
  change S.card ≤ _
  rw [← Fintype.card_coe]
  calc
    _ ≤ Fintype.card (Σ f : A → Fin (k+1), (b : B) → ↥(shape f b)) :=
      Fintype.card_le_of_injective encode hinj
    _ = _ := by
      rw [Fintype.card_sigma]
      apply sum_congr rfl
      intro f _
      rw [Fintype.card_pi,reflectedSize]
      apply prod_congr rfl
      intro b _
      have hu : U f b ≤ k := Finset.sup_le fun a _ ↦ Nat.le_of_lt_succ (f a).isLt
      rw [Fintype.card_coe]
      dsimp [shape]
      rw [Nat.card_Icc]
      change k-U f b+1-L f b = k+1-L f b-U f b
      omega

#print axioms reflected_orders_le
end
end KiwiLean.P6c
