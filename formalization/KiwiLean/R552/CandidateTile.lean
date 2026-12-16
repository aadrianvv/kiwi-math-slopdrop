import KiwiLean.R552.ResidualFibres
import KiwiLean.R552.ExposureTransfer

/-!
# Realizing retained patterns by genuine rectangular cells

The finite cutoff on types follows from the ambient vertex count.
At the target coefficient, a nonzero fibre forces its minimum defect
to be at most s. It is harmless to discard all other fibres here.
-/

set_option autoImplicit false
noncomputable section
open Finset SimpleGraph
namespace KiwiLean.R552.Profile

open Sparse
variable {q d r s : ℕ} (G : SimpleGraph (BlockVertices q d))

def markers (r : ℕ) := visible G (blockGraph q d) (bad G (blockGraph q d) r)

def ready (s r : ℕ) : Prop :=
  (additions (blockGraph q d) G).card ≤ r^2 ∧ 11*r < d ∧ s ≤ q*d

def active (s r : ℕ) : Finset (Finset (Sym2 (BlockVertices q d))) := by
  classical
  exact (candidates G (blockGraph q d) r).filter fun F =>
    ready G s r ∧ bundled G (markers G r) (q*d-s) F ≠ 0

variable {G} {F : Finset (Sym2 (BlockVertices q d))}

private lemma choose_cells (U : Finset (BlockVertices q d))
    (hu : ∀ v ∈ U, v ∉ bad G (blockGraph q d) r)
    (hsize : Fintype.card (BlockVertices q d) ≤ U.card + 8*r) :
    ∃ C : Fin q → Cell, (∀ i, Near (C i).graph r) ∧ (∀ i, (C i).size ≤ d) ∧
      (∀ i, d ≤ (C i).size + 8*r) ∧
      2 * (∑ i, (C i).size) + (∑ i, (C i).gap) = U.card ∧
      inducedPolynomial (G ⊓ blockGraph q d) U = ∏ i, (C i).poly := by
  have he (i : Fin q) := Cell.realize (Fibres.near U i G hu)
  simp only [Fintype.card_coe] at he
  choose C hC hsum hp hn using he
  refine ⟨C,hn,?_,?_,?_,?_⟩
  · intro i
    rw [hC]
    exact (min_le_left _ _).trans (by simpa using card_le_univ (Fibres.Left U i))
  · intro i
    have hl := Fibres.side_lower U i hsize Sum.inl_injective
    have hr := Fibres.side_lower U i hsize Sum.inr_injective
    rw [hC]
    change d ≤ (Fibres.Left U i).card + 8*r at hl
    change d ≤ (Fibres.Right U i).card + 8*r at hr
    omega
  · rw [mul_sum,← sum_add_distrib,← Fibres.side_total U]
    exact sum_congr rfl fun i _ => hsum i
  · rw [Fibres.product]
    exact prod_congr rfl fun i _ => (hp i).symm

theorem realize_active (hF : F ∈ active G s r) :
    ∃ T : Tile q s d r, ∀ b ≤ q*d,
      contribution T.cell T.shift b = bundled G (markers G r) (q*d-b) F := by
  classical
  obtain ⟨hc,⟨hr,hd,hs⟩,hne⟩ := mem_filter.mp hF
  let U := remaining (bad G (blockGraph q d) r) F
  have hu : ∀ v ∈ U, v ∉ bad G (blockGraph q d) r := fun _ h => (mem_sdiff.mp h).2
  obtain ⟨hsize,hsmall⟩ := remaining_bounds hr hc
  obtain ⟨C,hnear,hlo,hhi,hsum,hp⟩ := choose_cells U hu hsmall
  have hcard : Fintype.card (BlockVertices q d) = 2*(q*d) := by
    simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]; ring
  change U.card + _ ≤ _ at hsize
  rw [hcard] at hsize
  let p := q*d - (F.card + ∑ i, (C i).size)
  have he : F.card + p + (∑ i, (C i).size) = q*d := by unfold p; omega
  have hb : (∑ i, (C i).gap) ≤ 2*p := by omega
  obtain ⟨hL,hM,_⟩ := (mem_exposed G).mp hc
  have hcount (b : ℕ) (hb : b ≤ q*d) :
      contribution C p b = bundled G (markers G r) (q*d-b) F := by
    rw [← contribution_coeff hnear he hb,markers,bundled_coeff hM hL,hp]
  have hps : p ≤ s := by
    by_contra hn
    rw [← hcount s hs,contribution,ite_eq_right hn] at hne
    contradiction
  have hdense (i) : 3*r < (C i).size := by have := hhi i; omega
  exact ⟨⟨C,p,hps,hb,hnear,hlo,hhi,hdense⟩,hcount⟩

def tile (G : SimpleGraph (BlockVertices q d)) (s r : ℕ) (F : ↥(active G s r)) : Tile q s d r :=
  (realize_active F.property).choose

theorem sum_tiles (G : SimpleGraph (BlockVertices q d)) (s r : ℕ) {b : ℕ} (hb : b ≤ q*d) :
    (∑ F : ↥(active G s r), contribution (tile G s r F).cell (tile G s r F).shift b) =
      ∑ F ∈ active G s r, bundled G (markers G r) (q*d-b) F := by
  rw [← sum_coe_sort (active G s r) (bundled G (markers G r) (q*d-b))]
  apply sum_congr rfl
  intro F _
  exact (realize_active F.property).choose_spec b hb

#print axioms realize_active
#print axioms sum_tiles
end KiwiLean.R552.Profile
