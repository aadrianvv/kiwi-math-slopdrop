import KiwiLean.P6b.ThresholdBox

/-! P6b §3: an inherited partition under any embedding. -/
namespace KiwiLean.P6b
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V W I : Type} [Fintype W]

section
variable [Fintype V]

theorem induced_mismatch_le (G : SimpleGraph V) (e : W ↪ V) (c : V → I) :
    mismatch (G.comap e).Adj (fun x y ↦ (c ∘ e) x ≠ (c ∘ e) y) ≤
      mismatch G.Adj (fun x y ↦ c x ≠ c y) := by
  unfold mismatch
  refine card_le_card_of_injOn (fun p : W × W ↦ (e p.1,e p.2)) ?_ ?_
  · rintro ⟨x,y⟩ hxy
    exact mem_differences.mpr (mem_differences.mp hxy)
  · intro p _ q _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))

theorem induced_radius_le (G : SimpleGraph V) (e : W ↪ V) (c : V → I) :
    editRadius (G.comap e) (c ∘ e) ≤ editRadius G c :=
  Nat.sqrt_le_sqrt (induced_mismatch_le G e c)

end

variable [DecidableEq V]

def backset (e : W ↪ V) (A : Finset V) := univ.filter (fun w ↦ e w ∈ A)

@[simp] theorem mem_backset {e : W ↪ V} {A : Finset V} {w : W} :
    w ∈ backset e A ↔ e w ∈ A := by
  simp [backset]

theorem backset_card_le (e : W ↪ V) (A : Finset V) : (backset e A).card ≤ A.card :=
  card_le_card_of_injOn e (fun _ hw ↦ mem_backset.mp hw) e.injective.injOn

theorem backset_card_eq (e : W ↪ V) (A : Finset V) (ha : ∀ y ∈ A, y ∈ Set.range e) :
    (backset e A).card = A.card := by
  refine le_antisymm (backset_card_le e A) (le_trans (card_le_card ?_) (card_image_le (f := e)))
  intro y hy
  obtain ⟨w,rfl⟩ := ha y hy
  exact mem_image.mpr ⟨w,mem_backset.mpr hy,rfl⟩

variable [Fintype V] [DecidableEq W]

theorem card_le_backset_add (e : W ↪ V) (A : Finset V) (t : ℕ)
    (h : Fintype.card V = Fintype.card W + t) : A.card ≤ (backset e A).card + t := by
  have he : backset e (Aᶜ) = (backset e A)ᶜ := by ext w; simp
  have hc := backset_card_le e (Aᶜ)
  rw [he] at hc
  have h₁ := Finset.card_compl_add_card A
  have h₂ := Finset.card_compl_add_card (backset e A)
  omega

theorem induced_color_card (e : W ↪ V) (c : V → I) (t : ℕ)
    (h : Fintype.card V = Fintype.card W + t) (i : I) :
    (colorPart (c ∘ e) i).card ≤ (colorPart c i).card ∧
      (colorPart c i).card ≤ (colorPart (c ∘ e) i).card + t := by
  have he : backset e (colorPart c i) = colorPart (c ∘ e) i := by
    ext w
    simp [colorPart]
  rw [← he]
  exact ⟨backset_card_le _ _,card_le_backset_add e _ t h⟩

/-- Deleting t vertices can move any class proportion by at most t/n.
The denominator in the error term is the original order n. -/
theorem induced_partMass [Nonempty W] (e : W ↪ V) (c : V → I) (t : ℕ)
    (h : Fintype.card V = Fintype.card W + t) (i : I) :
    |partMass (c ∘ e) i - partMass c i| ≤ (t:ℝ) / Fintype.card V := by
  let a := ((colorPart c i).card:ℝ)
  let b := ((colorPart (c ∘ e) i).card:ℝ)
  let n := (Fintype.card V:ℝ)
  let m := (Fintype.card W:ℝ)
  obtain ⟨hl,hr⟩ := induced_color_card e c t h i
  have h₁ : b ≤ a := Nat.cast_le.mpr hl
  have h₂ : a ≤ b + t := by dsimp only [a,b]; exact_mod_cast hr
  have h₃ : b ≤ m := Nat.cast_le.mpr (card_le_univ _)
  have he : n = m + t := by dsimp only [n,m]; exact_mod_cast h
  have hm : 0 < m := by dsimp only [m]; positivity
  have hn : 0 < n := by rw [he]; positivity
  have hu : b / m ≤ a / n + t / n := by
    rw [← add_div,div_le_div_iff₀ hm hn,he,mul_add,add_mul,mul_comm (t:ℝ) m]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ hm.le)
      (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _))
  have hd : a / n - t / n ≤ b / m := by
    rw [← sub_div,div_le_div_iff₀ hn hm,he,mul_add]
    exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr h₂) hm.le).trans
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  change |b / m - a / n| ≤ t / n
  exact abs_le.mpr ⟨by linarith only [hd],by linarith only [hu]⟩

#print axioms induced_mismatch_le
#print axioms induced_partMass
end
end KiwiLean.P6b
