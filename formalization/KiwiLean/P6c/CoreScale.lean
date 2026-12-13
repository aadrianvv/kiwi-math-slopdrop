import KiwiLean.P6c.CoreToLayer
import KiwiLean.P6c.SparseLossScale
import KiwiLean.P6c.SectorTopup

/-! The structural extraction bounds imply a fixed normalized defect loss
and at most a constant number of missing incidences. Once the former exceeds
the top-up cost, the canonical competitor strictly beats the defective order. -/
namespace KiwiLean.P6c.Structure
open Finset
open scoped Classical
noncomputable section

/-- A common rate for both leaf degrees and the common witness set. -/
def coreRate (B : ℕ) : ℝ := 1 / (4 * (B:ℝ))

def coreMargin (r B : ℕ) : ℝ := coreRate B / (10 * (4:ℝ)^r)

/-- Uniform sufficient population for the loss to dominate the top-up. -/
def coreOnset (r B K : ℕ) : ℕ :=
  ⌈topupCost r (coreRate B) (r*r + 2*K*K) / coreMargin r B⌉₊ + 1

theorem coreRate_le_q {B n q : ℕ} (hB : 0 < B) (hs : n ≤ 4*B*q) :
    coreRate B * (n:ℝ) ≤ q := by
  unfold coreRate
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm (q:ℝ)]
  exact_mod_cast hs

theorem core_cost_lt {r B K n : ℕ} (hB : 0 < B) (hn : coreOnset r B K ≤ n) :
    topupCost r (coreRate B) (r*r + 2*K*K) < coreMargin r B * (n:ℝ) := by
  let c := topupCost r (coreRate B) (r*r + 2*K*K) / coreMargin r B
  have hc : ⌈c⌉₊ < n := hn
  have hr : ((⌈c⌉₊ : ℕ):ℝ) < n := by exact_mod_cast hc
  have hs : c < n := (Nat.le_ceil c).trans_lt hr
  have hp : 0 < coreMargin r B := by unfold coreMargin coreRate; positivity
  rw [mul_comm (coreMargin r B) (n:ℝ)]
  exact (div_lt_iff₀ hp).mp hs

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
variable {C : Finset V} {r q K B : ℕ}

/-- An absolute, count-preserving competitor for every mixed or internally
comparable core below the complete join threshold. -/
theorem Core.defect_beaten (H : Core r q K C) (hB : 0 < B)
    (hs : Fintype.card V ≤ 4*B*q) (hn : coreOnset r B K ≤ Fintype.card V)
    (hm : comparisonCount V ≤ r*(Fintype.card V-r)) (hbad : coreDefect C) :
    ∃ u : ↥C → ℕ, (∀ a, u a ≤ Fintype.card V-r) ∧ (∑ a, u a) = comparisonCount V ∧
      @comparisonCount (Fin (Fintype.card V-r) ⊕ ↥C) _
        (layerOrder (canonicalNeighbors (Fintype.card V-r) u)) = comparisonCount V ∧
      KiwiLean.P6a.extensions V < layerExtensionCount (canonicalNeighbors (Fintype.card V-r) u) := by
  have hn' : 0 < Fintype.card V := by unfold coreOnset at hn; omega
  have hnR : (0:ℝ) < Fintype.card V := by exact_mod_cast hn'
  have hc : Fintype.card ↥C = r := by rw [Fintype.card_coe, H.size_eq]
  have hl : Fintype.card ↥(Cᶜ) = Fintype.card V-r := by
    rw [Fintype.card_coe, Finset.card_compl, H.size_eq]
  have hv : Fintype.card ↥C + Fintype.card ↥(Cᶜ) = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (coreSplit C)
  have hr : 0 < coreRate B := by unfold coreRate; positivity
  have hq := coreRate_le_q hB hs
  have hgood : coreRate B * (Fintype.card V:ℝ) ≤ (coreGood C).card :=
    hq.trans (by exact_mod_cast H.good_lower)
  let d := layerDegree (coreIncidence C)
  have hd (a : ↥C) : coreRate B * (Fintype.card V:ℝ) ≤ d a :=
    hq.trans (by exact_mod_cast (H.degree_bounds a).1)
  have hcap (a : ↥C) : d a ≤ Fintype.card ↥(Cᶜ) := (H.degree_bounds a).2
  have hsum : (∑ a, d a) + coreExcess C = comparisonCount V := core_total C
  have hfit : (∑ a, d a) + coreExcess C ≤ Fintype.card ↥C * Fintype.card ↥(Cᶜ) := by
    rw [hsum,hc,hl]
    exact hm
  have hw := canonical_fraction_eq_W d hcap
  rw [hv] at hw
  have hloss : (Fintype.card V:ℝ)^Fintype.card ↥C *
        ((KiwiLean.P6a.extensions V:ℝ)/(Fintype.card V).factorial) +
      coreMargin (Fintype.card ↥C) B ≤ (Fintype.card V:ℝ)^Fintype.card ↥C * Local.W d := by
    rw [← hw]
    exact orientation_loss_scaled (coreSplit C) (coreIncidence C) (coreLower C)
      core_lower_le H.upper_le (coreGood C) coreGood_incidence hbad hn' (coreRate B) hr.le hgood
  have hcost : topupCost (Fintype.card ↥C) (coreRate B) (r*r + 2*K*K) <
      coreMargin (Fintype.card ↥C) B * (Fintype.card V:ℝ) := by
    rw [hc]
    exact core_cost_lt hB hn
  obtain ⟨u,hu,hu',hcmp,hbetter⟩ :=
    absorb_topup_loss d hnR hr hd hcap H.excess_bound hfit hloss hcost
  rw [← hl]
  refine ⟨u,hu,hu'.trans hsum,hcmp.trans hsum,?_⟩
  rw [hv] at hbetter
  by_contra! hno
  have hle : (layerExtensionCount (canonicalNeighbors (Fintype.card ↥(Cᶜ)) u):ℝ) ≤
      KiwiLean.P6a.extensions V := by exact_mod_cast hno
  exact hbetter.not_ge (div_le_div_of_nonneg_right hle (by positivity))

#print axioms coreRate_le_q
#print axioms core_cost_lt
#print axioms Core.defect_beaten
end
end KiwiLean.P6c.Structure
