import KiwiLean.S0369.Aspect

namespace KiwiLean.S0369

open Finset

variable {α : Type*} [Add α] [DecidableEq α]

def genericFullSum (A B : Finset α) : Finset α :=
  (A.product B).image (fun p ↦ p.1 + p.2)

def genericRestrictedSum (G : Finset (α × α)) : Finset α :=
  G.image (fun p ↦ p.1 + p.2)

theorem genericFullSum_card_le (A B : Finset α) (G : Finset (α × α))
    (hG : G ⊆ A.product B) :
    (genericFullSum A B).card ≤ (genericRestrictedSum G).card +
      ((A.product B).card - G.card) := by
  have hunion : G ∪ (A.product B \ G) = A.product B :=
    Finset.union_sdiff_of_subset hG
  have hfull : genericFullSum A B = genericRestrictedSum G ∪
      ((A.product B \ G).image (fun p ↦ p.1 + p.2)) := by
    rw [genericFullSum, genericRestrictedSum, ← Finset.image_union]
    congr 1
    exact hunion.symm
  have hcard : ((A.product B \ G).card) = (A.product B).card - G.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hG]
  have hmain : (genericFullSum A B).card ≤ (genericRestrictedSum G).card +
      ((A.product B \ G).image (fun p ↦ p.1 + p.2)).card := by
    rw [hfull]
    exact Finset.card_union_le _ _
  calc
    (genericFullSum A B).card ≤ (genericRestrictedSum G).card +
        ((A.product B \ G).image (fun p ↦ p.1 + p.2)).card := hmain
    _ ≤ (genericRestrictedSum G).card + (A.product B \ G).card :=
      Nat.add_le_add_left Finset.card_image_le _
    _ = (genericRestrictedSum G).card + ((A.product B).card - G.card) := by rw [hcard]

theorem s0369_arbitrary_triple_upper (A B : Finset α) (G : Finset (α × α))
    (hG : G ⊆ A.product B) (_hBA : B.card ≤ A.card) {ε : ℝ}
    (hdensity : (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (G.card : ℝ))
    (hsmall : (genericRestrictedSum G).card < A.card) :
    ((genericFullSum A B).card : ℝ) ≤ (1 + ε * (B.card : ℝ)) * (A.card : ℝ) := by
  have hGcard : G.card ≤ (A.product B).card := Finset.card_le_card hG
  have hrestrict : (genericRestrictedSum G).card ≤ A.card := Nat.le_of_lt hsmall
  have hnat := (genericFullSum_card_le A B G hG).trans
    (Nat.add_le_add_right hrestrict ((A.product B).card - G.card))
  have hcast : ((genericFullSum A B).card : ℝ) ≤ (A.card : ℝ) +
      (((A.product B).card - G.card : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Finset.product_eq_sprod] at hGcard hcast
  rw [Finset.card_product] at hGcard hcast
  rw [Nat.cast_sub hGcard] at hcast
  push_cast at hcast
  have hdrop : ((A.card : ℝ) * (B.card : ℝ) - (G.card : ℝ)) ≤
      ε * (A.card : ℝ) * (B.card : ℝ) := by linarith
  calc
    ((genericFullSum A B).card : ℝ) ≤ (A.card : ℝ) +
        ((A.card : ℝ) * (B.card : ℝ) - (G.card : ℝ)) := hcast
    _ ≤ (A.card : ℝ) + ε * (A.card : ℝ) * (B.card : ℝ) := by linarith
    _ = (1 + ε * (B.card : ℝ)) * (A.card : ℝ) := by ring

theorem no_uniform_constants_density (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (c C : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ (m q : ℕ), ∃ (_ : 2 ≤ q),
      δ * ((q : ℝ) ^ (m + 1 + 1) * ((m : ℝ) + 1 + 1)) ≤
          ((graphPairs (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
            (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) ∧
      ((graphSum (Finset.univ : Finset (Fin (m + 1 + 1) → Fin q))
        (Finset.univ : Finset (Fin (m + 1 + 1)))).card : ℝ) < (q : ℝ) ^ (m + 1 + 1) ∧
      (∀ (A : Finset (Fin (m + 1 + 1) → Fin q)) (I : Finset (Fin (m + 1 + 1))),
        c * (q : ℝ) ^ (m + 1 + 1) ≤ (A.card : ℝ) →
        c * ((m + 1 + 1 : ℕ) : ℝ) ≤ (I.card : ℝ) →
        C * (q : ℝ) ^ (m + 1 + 1) < ((fullSum A I).card : ℝ)) := by
  have h := no_uniform_constants (1 - δ) (by linarith) (by linarith) c C hc0 hc1
  rcases h with ⟨m, q, hq, hdensity, hsum, hrect⟩
  have heq : 1 - (1 - δ) = δ := by ring
  rw [heq] at hdensity
  exact ⟨m, q, hq, hdensity, hsum, hrect⟩

#print axioms KiwiLean.S0369.genericFullSum_card_le
#print axioms KiwiLean.S0369.s0369_arbitrary_triple_upper
#print axioms KiwiLean.S0369.no_uniform_constants_density

end KiwiLean.S0369
