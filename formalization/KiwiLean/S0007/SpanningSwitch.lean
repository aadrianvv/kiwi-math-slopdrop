import KiwiLean.S0007.ExtraAttachment
import KiwiLean.S0007.ShapeComparisons

/-! The spanning-core exclusion in S0007 §4. The number of added degree
units and the two old side masses give an explicit, finite certificate
that an actual supergraph with a second attachment cannot maximize
Kemeny's constant. No resistance estimates are hypotheses. -/
open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def leftVertices (V W : Type*) [Fintype V] [Fintype W] : Finset (V ⊕ W) :=
  Finset.univ.filter (fun x ↦ x.isLeft = true)

/-- If the extremal core already spans, the second attachment costs
one third of every old degree-weighted cross-pair. The gain from all
other new edges is bounded solely by their total degree increase.
The theorem applies at every starting vertex. -/
theorem spanning_second_attachment_not_max (A : Network V) (B : Network W)
    (p : V) (q : W) (b : V) (hbp : b ≠ p) (hunit : 1 ≤ A.c b p)
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (hG : G.Connected)
    (hc : ∀ u v, (addUnit (unitJoin A B p q) (.inl b) (.inr q)).c u v ≤ (ofGraph G hG).c u v)
    (hbudget :
       let J := unitJoin A B p q
       let C := ofGraph G hG
       let L := leftVertices V W
       Fintype.card (V ⊕ W) * (volume C-volume J) <
         ((1/3:ℝ)*massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ)/volume C)
    (s : V ⊕ W) :
    randomTarget (ofGraph G hG) s < randomTarget (unitJoin A B p q) s := by
  let : Nontrivial (V ⊕ W) :=
    ⟨⟨Sum.inl p,Sum.inr q,by simp⟩⟩
  let J := unitJoin A B p q
  let C := ofGraph G hG
  let L := leftVertices V W
  let n := (Fintype.card (V ⊕ W) : ℝ)
  let d := degreeMass J
  let D := degreeMass C
  let δ := fun i ↦ D i-d i
  have hedge (u v : V ⊕ W) : J.c u v ≤ C.c u v := by
    apply le_trans _ (hc u v)
    change J.c u v ≤ J.c u v + _*_ + _*_
    have h₁ := mul_nonneg (KiwiLean.S0001.Cut.cutDelta_nonneg (Sum.inl b : V⊕W) u)
                  (KiwiLean.S0001.Cut.cutDelta_nonneg (Sum.inr q : V⊕W) v)
    have h₂ := mul_nonneg (KiwiLean.S0001.Cut.cutDelta_nonneg (Sum.inr q : V⊕W) u)
                  (KiwiLean.S0001.Cut.cutDelta_nonneg (Sum.inl b : V⊕W) v)
    linarith
  have hδ (u : V ⊕ W) : 0 ≤ δ u := sub_nonneg.mpr (Finset.sum_le_sum fun v _ ↦ hedge u v)
  have heqd : d+δ=D := by ext u; change d u+(D u-d u)=D u; ring
  have hmass : volume J+weightMass δ = volume C := by
    change weightMass d+weightMass δ=weightMass D
    rw [← weightMass_add,heqd]
  have hcross : ∀ i∈L, ∀ j∈Lᶜ, resistance C i j + 1/3 ≤ resistance J i j := by
    rintro (i|i) hi (j|j) hj
    · simp [L,leftVertices] at hj
    · exact one_third_extra_attachment A B p q b hbp hunit C (Function.Embedding.refl _) hc i j
    · simp [L,leftVertices] at hi
    · simp [L,leftVertices] at hi
  have hcross' : ∀ j∈Lᶜ, ∀ i∈L, resistance C j i + 1/3 ≤ resistance J j i := by
    intro j hj i hi
    rw [resistance_symm C j i,resistance_symm J j i]
    exact hcross i hi j hj
  have hray (i j : V⊕W) : resistance C i j ≤ resistance J i j :=
    rayleigh_embedded J C (Function.Embedding.refl _) hedge i j
  have hold := cross_loss (d:=d) (R₀:=resistance J) (R:=resistance C) L Lᶜ (1/3)
    (disjoint_compl_right) (degreeMass_nonneg J)
    (fun i j ↦ mul_le_mul_of_nonneg_left (hray i j)
      (mul_nonneg (degreeMass_nonneg J i) (degreeMass_nonneg J j))) hcross hcross'
  have hK : 0 ≤ weightedK d (resistance J) :=
    div_nonneg (div_nonneg (weightSum_nonneg (degreeMass_nonneg J) (degreeMass_nonneg J)
      (resistance_nonneg J)) (by norm_num)) (volume_pos J).le
  have hbound := added_mass_with_loss (d:=d) (δ:=δ) (R₀:=resistance J) (R:=resistance C)
    (n:=n) (volume_pos J) hδ (degreeMass_nonneg J) hK
    (fun i j ↦ (resistance_lt_card G hG i j).le) (by dsimp only [n]; positivity) hold
  rw [heqd] at hbound
  have hnmass : weightMass d+weightMass δ = volume C := hmass
  rw [hnmass] at hbound
  have hΔ : volume C-volume J=weightMass δ := by linarith only [hmass]
  change n*(volume C-volume J) < (1/3*massOn d L*massOn d Lᶜ)/volume C at hbudget
  rw [hΔ] at hbudget
  rw [kemeny_eq_weighted_resistance, kemeny_eq_weighted_resistance]
  change weightedK D (resistance C) < weightedK d (resistance J)
  linarith only [hbudget,hbound]

#print axioms spanning_second_attachment_not_max
end KiwiLean.S0007.Electrical
