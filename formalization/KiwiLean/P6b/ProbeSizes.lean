import KiwiLean.P6b.ProbeChamber
import KiwiLean.P6b.Reassignment
import KiwiLean.P6b.TwoPartProjection

/-! Exact class-size accounting before and after restoring assigned
vertices. We always divide the base counts by the original order. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {U V W I : Type}

def placed (e : W ⊕ U ≃ V) (c : V → I) (g : U → I) (x : V) :=
  Sum.elim (c ∘ baseMap e) g (e.symm x)

@[simp] theorem placed_left (e : W ⊕ U ≃ V) (c : V → I) (g : U → I) (w : W) :
    placed e c g (baseMap e w) = c (baseMap e w) := by
  change Sum.elim (c ∘ baseMap e) g (e.symm (e (.inl w))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem placed_right (e : W ⊕ U ≃ V) (c : V → I) (g : U → I) (u : U) :
    placed e c g (returned e u) = g u := by
  change Sum.elim (c ∘ baseMap e) g (e.symm (e (.inr u))) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable [Fintype W] [Fintype U] [Fintype V]

def baseSize (e : W ⊕ U ≃ V) (c : V → I) (i : I) := (colorPart (c ∘ baseMap e) i).card

omit [Fintype W] in
theorem placed_moves [DecidableEq V] (e : W ⊕ U ≃ V) (c : V → I) (g : U → I) :
    (moved c (placed e c g)).card ≤ Fintype.card U := by
  have hh : moved c (placed e c g) ⊆ univ.image (returned e) := by
    intro x hx
    obtain ⟨w|u,rfl⟩ := e.surjective x
    · exact False.elim ((mem_moved.mp hx) (placed_left e c g w).symm)
    · exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
  exact (card_le_card hh).trans (card_image_le.trans_eq card_univ)

omit [Fintype U] in
theorem cross_base (G : SimpleGraph V) (e : W ⊕ U ≃ V) (c : V → I) (w : W) :
    (crossMiss (G.comap (baseMap e)) (c ∘ baseMap e) w).card ≤
      (crossMiss G c (baseMap e w)).card := by
  apply card_le_card_of_injOn (baseMap e)
  · intro x hx
    have hh := (mem_crossMiss (G := G.comap (baseMap e)) (c := c ∘ baseMap e)
      (x := w) (y := x)).mp hx
    exact mem_crossMiss.mpr hh
  · exact (baseMap e).injective.injOn

variable [DecidableEq I]

private theorem size_boole (c : V → I) (i : I) :
    (colorPart c i).card = ∑ x, if c x = i then (1:ℕ) else 0 := by
  rw [sum_boole,Nat.cast_id]
  apply congrArg Finset.card
  ext y
  simp [colorPart]

theorem split_size (e : W ⊕ U ≃ V) (c : V → I) (g : U → I)
    (hg : ∀ u, c (returned e u) = g u) (i : I) :
    (colorPart c i).card = restore g (baseSize e c) i := by
  have he := e.sum_comp (fun x ↦ if c x = i then (1:ℕ) else 0)
  rw [Fintype.sum_sum_type] at he
  change (∑ w, if c (baseMap e w) = i then (1:ℕ) else 0) +
      (∑ u, if c (returned e u) = i then (1:ℕ) else 0) = _ at he
  simp only [hg] at he
  rw [size_boole,restore,baseSize,size_boole,← he]
  simp only [Function.comp_apply,sum_boole,Nat.cast_id,assigned]

theorem placed_size (e : W ⊕ U ≃ V) (c : V → I) (g : U → I) (i : I) :
    (colorPart (placed e c g) i).card = restore g (baseSize e c) i := by
  rw [split_size e _ g (placed_right e c g)]
  have he : placed e c g ∘ baseMap e = c ∘ baseMap e :=
    funext (placed_left e c g)
  have hb : baseSize e (placed e c g) = baseSize e c := by
    funext j
    unfold baseSize
    rw [he]
  rw [hb]

omit [Fintype V] [Fintype U] [DecidableEq I] in
theorem base_total [Fintype I] (e : W ⊕ U ≃ V) (c : V → I) :
    ∑ i, baseSize e c i = Fintype.card W := by
  simpa [baseSize,colorPart] using sum_fiberwise univ (c ∘ baseMap e) (fun _ ↦ (1:ℕ))

section
variable {X Y : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
    {v : I → ℝ}

theorem base_masses (e : ∀ j, Y j ⊕ U ≃ X j) (c : ∀ j, X j → I)
    (hn : Tendsto (fun j ↦ (Fintype.card (X j):ℝ)) atTop atTop)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i))) (i : I) :
    Tendsto (fun j ↦ (baseSize (e j) (c j) i:ℝ)/Fintype.card (X j)) atTop (𝓝 (v i)) := by
  let g (j : ℕ) := c j ∘ returned (e j)
  have he : Tendsto (fun j ↦ (assigned (g j) i:ℝ)/Fintype.card (X j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun j ↦ ?_) (hn.const_div_atTop (Fintype.card U:ℝ))
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)
  have hh := (hm i).sub he
  rw [sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun j ↦ ?_)
  change ((colorPart (c j) i).card:ℝ)/Fintype.card (X j) - _ = _
  rw [split_size (e j) _ (g j) (fun _ ↦ rfl),restore,Nat.cast_add,add_div,add_sub_cancel_right]
end

#print axioms placed_size
#print axioms base_masses
end
end KiwiLean.P6b.Fibers
