import KiwiLean.P6b.ProbeSizes
import KiwiLean.P6b.ProbeControl
import KiwiLean.P6b.ProbeLoss
import KiwiLean.P6b.SpreadUpper

/-! Common data for both offset regimes of the moving lattice estimate.
The small fixed degree threshold depends on the desired chamber loss,
but not on how many vertices are subsequently probed. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion Finset Filter
open scoped Topology Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ} {p C δ ρ σ : ℝ} {H : ℝ → ℝ} {i₀ : I}

structure Params (t : ℕ) (H : ℝ → ℝ) (p : ℝ) (i₀ : I) (C δ : ℝ) : Prop where
  prof : Scalar.Profile H
  ht : 1 ≤ t
  hl : 1/((t : ℝ)+1) < p
  hu : p < 1/(t : ℝ)
  hI : Fintype.card I = t+1
  hC : 1 < C
  hδ : 0 < δ
  small : δ ≤ smallMass t p / 8
  chamber : ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (c : V → I),
      (∀ i, (smallMass t p/2)*n ≤ ((colorPart c i).card:ℝ)) →
      (∀ x, ((crossMiss G c x).card:ℝ) ≤ δ*n) →
      gridVolume G ≤ C * productWeight (fun i ↦ (colorPart c i).card) (Fintype.card V)

theorem params_exists {L : Type} [Fintype L] [LinearOrder L]
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i : L) (hI : Fintype.card L = t+1) (hC : 1 < C) :
    ∃ δ, Params t H p i C δ := by
  let _ : Nonempty L := ⟨i⟩
  have hb := (mass_equations ht hl hu).1
  obtain ⟨d,hd,hch⟩ := chamber_scale L hC (half_pos hb)
  refine ⟨min d (smallMass t p/8),h,ht,hl,hu,hI,hC,by positivity,min_le_right _ _,?_⟩
  filter_upwards [hch] with n hn
  intro V _ _ G c hm hc
  exact hn V G c hm fun x ↦ (hc x).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))

variable {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

def rel (t : ℕ) (H : ℝ → ℝ) (p : ℝ) {X : Type} [Fintype X] [DecidableEq X] (g : SimpleGraph X) :=
  gridVolume g / movingB t H p (Fintype.card X)

structure Near (t : ℕ) (H : ℝ → ℝ) (p : ℝ) (i₀ : I) (ρ σ : ℝ)
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (c : ∀ j, V j → I) : Prop where
  hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop
  hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p)
  hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i))
  he : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0)
  hcap : ∀ᶠ j in atTop, density (G j) ≤ cap p (Fintype.card (V j))
  hρ : 0 < ρ
  hscore : ∀ᶠ j in atTop, ρ ≤ gridVolume (G j) / graphB t H (G j)
  hσ : 0 < σ
  hratio : ∀ᶠ j in atTop, σ ≤ rel t H p (G j)

omit [Fintype I] in
theorem Near.order_top (h : Near t H p i₀ ρ σ G c) :
    Tendsto (fun j ↦ Fintype.card (V j)) atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  filter_upwards [h.hn.eventually (eventually_ge_atTop (n:ℝ))] with j hj
  exact_mod_cast hj

omit [Fintype I] in
theorem Near.sub (h : Near t H p i₀ ρ σ G c) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Near (V := fun j ↦ V (φ j)) t H p i₀ ρ σ (fun j ↦ G (φ j)) (fun j ↦ c (φ j)) :=
  ⟨h.hn.comp hφ,h.hx.comp hφ,fun i ↦ (h.hm i).comp hφ,h.he.comp hφ,
    hφ.eventually h.hcap,h.hρ,hφ.eventually h.hscore,h.hσ,hφ.eventually h.hratio⟩

theorem Near.vol (h : Near t H p i₀ ρ σ G c) (P : Params t H p i₀ C δ) :
    ∀ ε > 0, ∀ᶠ j in atTop, Real.exp ((Fintype.card (V j):ℝ)*
      ((∑ i, branchMass t p i₀ i * Real.log (branchMass t p i₀ i))-ε)) ≤ gridVolume (G j) := by
  have he := (branch_minimizer P.prof P.ht P.hl P.hu i₀ P.hI).2.2.2
  have hh := branch_exponential P.prof P.ht P.hl P.hu G h.hn h.hx h.hρ h.hscore
  rw [← he,neg_neg] at hh
  exact hh

theorem Params.lb (P : Params t H p i₀ C δ) (i : I) :
    smallMass t p / 2 < branchMass t p i₀ i := by
  obtain ⟨hb,hba,_⟩ := mass_equations P.ht P.hl P.hu
  unfold branchMass
  split
  · exact half_lt_self hb
  · exact (half_lt_self hb).trans hba

#print axioms params_exists
#print axioms Near.vol
end
end KiwiLean.P6b.Fibers
