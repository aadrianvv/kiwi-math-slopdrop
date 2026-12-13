import KiwiLean.P6b.TwoPartObjective
import KiwiLean.P6b.TwoPartMixedActual
import KiwiLean.P6b.TwoPartReciprocalSplit

/-! The two objective-specific estimates have the same quantitative
form. One first fixes the desired relative error, then the regularity
tolerance, and only afterwards the number of isolates. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Extremes Finset
open scoped Classical
noncomputable section

def SmallTouch {V X A : Type} [Fintype X] (G : SimpleGraph V) (e : X ⊕ A ≃ V)
    (δ : ℝ) : Prop :=
  ∀ (a : A) (T : Finset X), (∀ w ∈ T, G.Adj (returned e a) (baseMap e w)) →
    (T.card:ℝ) ≤ δ*Fintype.card X

def Prepared (b τ δ : ℝ) : Prop :=
    ∃ N : ℕ,
    ∀ {V X A : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [DecidableEq A]
      (G : SimpleGraph V) [DecidableRel G.Adj] (e : X ⊕ A ≃ V) (f : X → Bool)
      (p x : ℝ) (lower : Bool),
      let B := G.comap (baseMap e)
      Fintype.card A ≠ 0 → N ≤ Fintype.card X → |partMass f true-b| ≤ δ →
      (∀ u, ((crossMiss B f u).card:ℝ) ≤ δ * Fintype.card X) →
      SmallTouch G e δ →
      (∀ u v, f u = f v → ¬ B.Adj u v) →
      (∀ u v, ¬ G.Adj (returned e u) (returned e v)) →
      density G ≤ cap p (Fintype.card V) → 0 ≤ x → Competitor lower p G x →
      (1-τ)*x ≤ coreFraction (colorPart f false).card (colorPart f true).card *
        multiplier lower b (Fintype.card A)
          (burden p (Fintype.card V) (Fintype.card A) (colorPart f true).card)

private theorem touched_adj {V X A : Type} [PartialOrder V] [Fintype X]
    (e : X ⊕ A ≃ V) (a : A) (w : X) (hw : w ∈ touched e a) :
    (compGraph V)ᶜ.Adj (returned e a) (baseMap e w) := (mem_filter.mp hw).2

theorem common_actual {b τ : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2)
    (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃ δ > 0, Prepared b τ δ := by
  obtain ⟨d,hd,M,hM⟩ := mixed_actual hb hb' (half_pos hτ)
  obtain ⟨a,ha,L,hL⟩ := reciprocal_split hb hb' hτ hτ'
  refine ⟨min d a,lt_min hd ha,max M L,?_⟩
  intro V X A _ _ _ _ _ _ _ _ G _ e f p x lower B hq hn hm hdeg ht hc hi hp hx hcomp
  let C := coreFraction (colorPart f false).card (colorPart f true).card
  let q := Fintype.card A
  let k := burden p (Fintype.card V) q (colorPart f true).card
  have hC : 0 ≤ C := by unfold C coreFraction; positivity
  cases lower
  · have hvol := hM G e f p (max_le_iff.mp hn).1 (hm.trans (min_le_left _ _))
      (fun u ↦ (hdeg u).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
      hc hi hp
    have hu : 1/2 ≤ U b k := by unfold U; linarith only [hb',show 0 ≤ b/((k:ℝ)+1) by positivity]
    change _ ≤ C * plusFactor b q k
    rw [plusFactor,ite_eq_right hq]
    calc
      _ ≤ (1-τ)*(C*(U b k+τ/2)) :=
        mul_le_mul_of_nonneg_left (hcomp.le.trans hvol) (sub_nonneg.mpr hτ'.le)
      _ = C*((1-τ)*(U b k+τ/2)) := by ring
      _ ≤ C*U b k := mul_le_mul_of_nonneg_left
        (by linarith only [mul_le_mul_of_nonneg_left hu hτ.le,sq_nonneg τ]) hC
  · obtain ⟨O,hG,hp',he⟩ := hcomp.fromOrder rfl
    let _ : PartialOrder V := O
    have hpos : 0 < series b k := by
      have hh := minusCost_ge_one hb.le q k
      rw [minusCost,ite_eq_right hq] at hh
      exact zero_lt_one.trans_le hh
    have hres : (1-τ)*series b k ≤ (extensions V:ℝ)*C := by
      subst G
      refine hL e f p (max_le_iff.mp hn).2 (hm.trans (min_le_right _ _))
        (fun u ↦ (hdeg u).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
        ?_ hc hi hp'
      intro u
      exact (ht u (touched e u) (touched_adj e u)).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    change _ ≤ C * (1/minusCost b q k)
    rw [minusCost,ite_eq_right hq,← mul_div_assoc,mul_one,le_div_iff₀ hpos]
    calc
      _ = x*((1-τ)*series b k) := by ring
      _ ≤ x*((extensions V:ℝ)*C) := mul_le_mul_of_nonneg_left hres hx
      _ = (x*(extensions V:ℝ))*C := (mul_assoc _ _ _).symm
      _ ≤ C := mul_le_of_le_one_left hC he

#print axioms common_actual
end
end KiwiLean.P6b.TwoPart
