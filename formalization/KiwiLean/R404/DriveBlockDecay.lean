import KiwiLean.R404.DriveBlockSmall
import KiwiLean.R404.DriveBlockEstimate

/-! Sublinear total cost of interior block refills, uniformly at all
meshes. For O(R²) disjoint outer blocks, the sum of the refill errors
on the inner blocks is o(R) as the block-to-terminal-distance ratio
tends to zero. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


theorem decay {ε C : ℝ} (p : 0 < ε) (c : 0 < C) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 20 ≤ t → ∀ n : ℕ, K*t ≤ n →
      ∀ (T : Query) (F : Finset Site), Separated F t → (∀ z ∈ F, Room T n z t) →
      ∀ R : ℝ, 0 < R → (F.card : ℝ) ≤ C*R^2 →
      ∑ z ∈ F, loss (T.vote n) (boxAround z (t/4)) ≤ ε*R := by
  obtain ⟨q,qp,rsw⟩ := critical_centered_annularSearch
  let δ := (q*ε/2)^2/C
  have dp : 0 < δ := by unfold δ;positivity
  obtain ⟨K,k,cost⟩ := low_search dp
  refine ⟨K,k,?_⟩
  intro t ht n big T F sep room R rp size
  let a := fun z => loss (T.vote n) (boxAround z (t/4))
  have sub (G : Finset Site) (s : G ⊆ F) (W) (h : Search (T.vote n) W)
      (low : ∀ z ∈ G, (crit).real (queried W (boxAround z t)) ≤ δ) :
      q * (∑ z ∈ G, a z) ≤ q * ε/2 * R := by
    have card : (G.card : ℝ) ≤ C*R^2 :=
      (show (G.card : ℝ) ≤ F.card by exact_mod_cast Finset.card_le_card s).trans size
    refine estimate h ht (fun z m => room z (s m)) (fun z _ => rsw z t ht)
      (fun _ m _ l e => sep (s m) (s l) e) low (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right card dp.le).trans_eq (by unfold δ;field_simp)
  let P := fun z => (crit).real (queried (sitesRead T n) (boxAround z t)) ≤ δ
  have i := sub _ (Finset.filter_subset P F) _ (vote_search T n) (fun _ m => (Finset.mem_filter.mp m).2)
  have j := sub _ (Finset.filter_subset (fun z => ¬ P z) F) _ (reverse_search T n)
    (fun z m => (cost t ht n big T z).resolve_left (Finset.mem_filter.mp m).2)
  change ∑ z ∈ F, a z ≤ ε*R
  rw [← Finset.sum_filter_add_sum_filter_not F P]
  apply le_of_mul_le_mul_left _ qp
  linarith only [i,j]

#print axioms decay

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
