module

public import KiwiLean.P6a.NearVolume
public import KiwiLean.P6a.PathVolume
public import KiwiLean.P6a.PathRemoval
public import KiwiLean.P6a.PartitionMass
public import KiwiLean.P6a.DegreeEntropy
public import KiwiLean.P6a.MassStability

/-! Stability at the upper volume rate. Few induced paths in the complement
give a first partition. Clipping and scalar rigidity merge its classes,
with the extra edit cost controlled by the increase of collision probability. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Real

private lemma collision_le {I : Type} [Fintype I] {x v : I → ℝ} {a : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hv : ∀ i, 0 ≤ v i) (ht : ∑ i, v i = 1)
    (h : ∀ i, |x i - v i| ≤ a) : ∑ i, x i ^ 2 ≤ ∑ i, v i ^ 2 + 2*a := by
  have hh := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (abs_le.mp (h i)).2 (add_nonneg (hx i) (hv i)))
  simp_rw [show ∀ i, (x i - v i)*(x i + v i) = x i^2 - v i^2 from fun i => by ring] at hh
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,hs,ht] at hh
  linarith

variable {h : ℝ → ℝ} {p ε : ℝ}

theorem graph_stability (H : Scalar.Profile h) (hp : 0 < p) (hp' : p < 1)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (hq : ∑ i, v i^2 = p) (he : -(∑ i, v i * log (v i)) = h p)
    (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      exp ((Fintype.card V:ℝ)*(-h p-δ)) ≤ gridVolume G →
      ∃ c : V → I, (∀ i, |partMass c i - v i| ≤ ε) ∧
        (mismatch G.Adj (fun x y => c x ≠ c y) : ℝ) ≤ ε*(Fintype.card V:ℝ)^2 := by
  obtain ⟨τ,hτ,η,hη,hm⟩ := H.mass_stability hp hp' v hv hs hq he
    (by positivity : 0 < ε/6)
  let a := min (ε/6) (min (η/2) (η/2*τ))
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ ε/6 := min_le_left _ _
  have ha₂ : a ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : a/τ ≤ η/2 := (div_le_iff₀ hτ).mpr
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b,hb,hrem⟩ := path_removal a ha
  have hpaths : NearVolume h p (fun {V} _ _ _ G _ =>
      ((badPaths G).card:ℝ) ≤ b*(Fintype.card V:ℝ)^3) := badPaths_volume H hp hp' hb
  have hdeg : NearVolume h p (fun G => degreeEntropy τ G ≤ h p + η/2) :=
    volume_degree_entropy H hp hp' (half_pos hη) hτ
  apply ((hpaths.and hdeg).and (density_stability H hp hp' ha)).imp
  intro V _ _ _ G _ hG
  obtain ⟨⟨hP,hD⟩,hd⟩ := hG
  obtain ⟨c,hc⟩ := hrem V G hP
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp (partMass_density c hc)
  have hg := partMass_entropy c hc hτ
  obtain ⟨b,hb⟩ := hm V (partMass c) (partMass_nonneg c) (partMass_sum c)
    (by linarith only [hd₂,hc₂,ha₂]) (by linarith only [hD,hg,ha₃])
  have hnear (i : I) : |partMass (b ∘ c) i - v i| ≤ ε/6 := by
    rw [partMass_comp]
    exact hb i
  have hcol := collision_le (partMass_nonneg _) (partMass_sum _) hv hs hnear
  refine ⟨b ∘ c,fun i => (hnear i).trans (by linarith),(mismatch_merge c b hc).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [hcol,hq,ha₁,hd₁,hc₁,hε]

end KiwiLean.P6a
