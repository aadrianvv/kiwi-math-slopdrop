module

public import KiwiLean.Wave9_6EmbedPath
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Derive the prescribed-endpoint odd-path lemma directly from Mathlib's
regularity predicate. Explicit constants suffice for the asymptotic application. -/
public section
namespace KiwiLean.Wave9_6
open Finset

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

private theorem interedges_count (X Y : Finset α) :
    (G.interedges X Y).card = ∑ x ∈ X, (neighborsIn G.Adj x Y).card := by
  change (Rel.interedges G.Adj X Y).card = _
  rw [Rel.interedges_eq_biUnion,card_biUnion]
  · simp [neighborsIn]
  · intro x _ y _ hne
    simp only [Function.onFun,disjoint_left]
    rintro z hx hy
    obtain ⟨a,_,ha⟩ := mem_map.mp hx
    obtain ⟨b,_,hb⟩ := mem_map.mp hy
    exact hne (congrArg Prod.fst (ha.trans hb.symm))

/-- For a regular pair, at most b vertices have d or fewer neighbors
in a target set that meets the size and degree thresholds. -/
theorem uniform_bad_degree {A B Y : Finset α} {ε : ℚ} {b d : ℕ}
    (hu : G.IsUniform ε A B) (hA : (A.card : ℚ)*ε ≤ (b:ℚ)+1)
    (hY : Y ⊆ B) (hY' : (B.card : ℚ)*ε ≤ (Y.card : ℚ))
    (hpos : 0 ≤ G.edgeDensity A B-ε)
    (hbig : (d : ℚ) ≤ (G.edgeDensity A B-ε)*(Y.card : ℚ)) :
    (A.filter fun x => (neighborsIn G.Adj x Y).card ≤ d).card ≤ b := by
  let X := A.filter fun x => (neighborsIn G.Adj x Y).card ≤ d
  change X.card ≤ b
  by_contra! hx
  have hXn : b+1 ≤ X.card := hx
  have hX' : (A.card : ℚ)*ε ≤ (X.card : ℚ) := hA.trans (by exact_mod_cast hXn)
  have huni := (abs_lt.mp (hu (s' := X) (filter_subset _ _) hY hX' hY')).1
  change -ε < G.edgeDensity X Y - G.edgeDensity A B at huni
  have hXp : (0:ℚ) < X.card := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hx)
  have hYp : (0:ℚ) < Y.card := by
    have hn : 0 < B.card := by
      by_contra! hn
      have hBz : B=∅ := card_eq_zero.mp (by omega)
      have hdz : G.edgeDensity A B=0 := by rw [hBz]; simp
      have hε := hu.pos
      linarith
    exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hu.pos) hY'
  have hedge : (G.interedges X Y).card ≤ X.card*d := by
    rw [interedges_count]
    calc
      _ ≤ ∑ x ∈ X, d := sum_le_sum fun x hx => (mem_filter.mp
        (show x ∈ A.filter (fun x => (neighborsIn G.Adj x Y).card ≤ d) from hx)).2
      _ = _ := by simp
  have upper : G.edgeDensity X Y ≤ G.edgeDensity A B - ε := by
    rw [SimpleGraph.edgeDensity_def]
    apply (div_le_iff₀ (mul_pos hXp hYp)).mpr
    calc
      _ ≤ (X.card:ℚ)*(d:ℚ) := by exact_mod_cast hedge
      _ ≤ (X.card:ℚ)*((G.edgeDensity A B-ε)*(Y.card:ℚ)) := by
        exact mul_le_mul_of_nonneg_left hbig hXp.le
      _ = _ := by ring
  linarith only [huni,upper]

/-- Specialize the bad degree to the number of allowed bad vertices. -/
theorem uniform_fewBadNeighbors {A B : Finset α} {ε : ℚ} {threshold b : ℕ}
    (hu : G.IsUniform ε A B) (hA : (A.card : ℚ)*ε ≤ (b:ℚ)+1)
    (hB : (B.card : ℚ)*ε ≤ (threshold : ℚ))
    (hpos : 0 ≤ G.edgeDensity A B-ε)
    (hbig : (b : ℚ) ≤ (G.edgeDensity A B-ε)*(threshold : ℚ)) :
    FewBadNeighbors G.Adj A B threshold b := by
  intro Y hY hYs
  exact uniform_bad_degree G hu hA hY (hB.trans (by exact_mod_cast hYs))
    hpos (hbig.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hYs) hpos))

omit [DecidableEq α] in
theorem uniform_largePairsMeet {A B : Finset α} {ε : ℚ} {b : ℕ}
    (hu : G.IsUniform ε A B) (hA : (A.card : ℚ)*ε ≤ (b:ℚ)+1)
    (hB : (B.card : ℚ)*ε ≤ (b:ℚ)+1) (hpos : ε ≤ G.edgeDensity A B) :
    LargePairsMeet G.Adj A B b := by
  intro X hX Y hY hXc hYc
  have hXn : b+1 ≤ X.card := hXc
  have hYn : b+1 ≤ Y.card := hYc
  have hh := (abs_lt.mp (hu hX hY (hA.trans (by exact_mod_cast hXn))
    (hB.trans (by exact_mod_cast hYn)))).1
  change -ε < G.edgeDensity X Y - G.edgeDensity A B at hh
  have hD : 0 < G.edgeDensity X Y := by linarith only [hh,hpos]
  have he : (G.interedges X Y).Nonempty := by
    by_contra! hn
    have hz : G.interedges X Y=∅ := hn
    rw [SimpleGraph.edgeDensity_def,hz,card_empty,Nat.cast_zero,zero_div] at hD
    exact (lt_irrefl 0 hD)
  obtain ⟨⟨x,y⟩,hxy⟩ := he
  obtain ⟨hx,hy,ha⟩ := (G.mem_interedges_iff).mp hxy
  exact ⟨x,hx,y,hy,ha⟩

/-- The original regular pair controls the search in arbitrarily
restricted, balanced or unbalanced pools. This permits deleting all
scaffold vertices before substitution, without slicing the pair. -/
theorem uniform_pair_odd_path_on_pools {A B X Y : Finset α}
    {u v : α} {ε : ℚ} {b k : ℕ}
    (hdis : Disjoint A B) (hu : u ∈ A) (hv : v ∈ B)
    (hX : X ⊆ A) (hY : Y ⊆ B) (huX : u ∉ X) (hvY : v ∉ Y)
    (hunif : G.IsUniform ε A B) (hdiv : (1:ℚ)/8 ≤ G.edgeDensity A B-ε)
    (hεA : (A.card : ℚ)*ε ≤ (b:ℚ)+1) (hεB : (B.card : ℚ)*ε ≤ (b:ℚ)+1)
    (hdegU : b < (neighborsIn G.Adj u Y).card)
    (hdegV : b < (neighborsIn G.Adj v X).card)
    (hsizeX : k+9*b+9 ≤ X.card) (hsizeY : k+8*b+8 ≤ Y.card) :
    HasPathIn G.Adj (insert u (insert v (X ∪ Y))) u v (2*k+3) := by
  let threshold := 8*(b+1)
  have hb : (b:ℚ)+1 ≤ (threshold:ℚ) := by
    dsimp [threshold]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) b]
  have hρ : 0 ≤ G.edgeDensity A B-ε := by linarith only [hdiv]
  have hlarge : (b : ℚ) ≤ (G.edgeDensity A B-ε)*(threshold : ℚ) := by
    have hp := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (α := ℚ) threshold)
    dsimp [threshold] at hp ⊢
    push_cast at hp ⊢
    linarith
  have hA := uniform_fewBadNeighbors G hunif hεA (hεB.trans hb) hρ hlarge
  have hB := uniform_fewBadNeighbors G hunif.symm hεB (hεA.trans hb)
    (by rwa [SimpleGraph.edgeDensity_comm]) (by rwa [SimpleGraph.edgeDensity_comm])
  have hs := uniform_largePairsMeet G hunif hεA hεB (by linarith only [hρ])
  obtain ⟨R,hR,hRc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hdegV)
  have hRX : R⊆X := hR.trans (filter_subset _ _)
  refine odd_path_with_reserve_on G.Adj (fun h => G.symm.symm _ _ h) hdis hu hv
    hX hY huX hvY hRX (fun x hx => G.symm.symm _ _ (mem_filter.mp (hR hx)).2)
    (by omega) hA hB hs hdegU ?_ ?_
  · rw [card_sdiff_of_subset hRX,hRc]
    dsimp [threshold]
    omega
  · dsimp [threshold]
    omega

private theorem card_neighbors_erase (x y : α) (B : Finset α) :
    (neighborsIn G.Adj x B).card ≤ (neighborsIn G.Adj x (B.erase y)).card+1 := by
  have he : neighborsIn G.Adj x (B.erase y) = (neighborsIn G.Adj x B).erase y := by
    ext z
    simp only [neighborsIn,mem_filter,mem_erase]
    tauto
  rw [he]
  by_cases hy : y ∈ neighborsIn G.Adj x B
  · rw [card_erase_of_mem hy]
    have hn := card_pos.mpr ⟨y,hy⟩
    omega
  · rw [erase_eq_of_notMem hy]
    omega

/-- Prescribed opposite-endpoint odd paths in a regular balanced pair.
The pair density exceeds ε by at least 1/8. Here b can be taken to be the
ceiling of ε times the part size. Both endpoint degrees must be at least
b+2. The result gives every odd length 2k+3 with k+9b+10 no larger
than the part size, sufficient with an O(ε) loss. -/
theorem uniform_pair_odd_path {A B : Finset α} {u v : α} {ε : ℚ} {b k : ℕ}
    (hdis : Disjoint A B) (hbal : A.card = B.card)
    (hu : u ∈ A) (hv : v ∈ B) (hunif : G.IsUniform ε A B)
    (hdiv : (1:ℚ)/8 ≤ G.edgeDensity A B-ε)
    (hεb : (A.card : ℚ)*ε ≤ (b:ℚ)+1)
    (hdegU : b+2 ≤ (neighborsIn G.Adj u B).card)
    (hdegV : b+2 ≤ (neighborsIn G.Adj v A).card)
    (hsize : k+9*b+10 ≤ A.card) :
    HasPathIn G.Adj (A ∪ B) u v (2*k+3) := by
  let threshold := 8*(b+1)
  have hεb' : (B.card : ℚ)*ε ≤ (b:ℚ)+1 := by rw [← hbal]; exact hεb
  have hεs : (A.card : ℚ)*ε ≤ (threshold : ℚ) := by
    dsimp [threshold]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) b]
  have hεs' : (B.card : ℚ)*ε ≤ (threshold : ℚ) := by rw [← hbal]; exact hεs
  have hρ : 0 ≤ G.edgeDensity A B-ε := by linarith only [hdiv]
  have hlarge : (b : ℚ) ≤ (G.edgeDensity A B-ε)*(threshold : ℚ) := by
    have hp := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (α := ℚ) threshold)
    dsimp [threshold] at hp ⊢
    push_cast at hp ⊢
    linarith
  have hA := uniform_fewBadNeighbors G hunif hεb hεs' hρ hlarge
  have hB := uniform_fewBadNeighbors G hunif.symm hεb' hεs
    (by rwa [SimpleGraph.edgeDensity_comm]) (by rwa [SimpleGraph.edgeDensity_comm])
  have hs := uniform_largePairsMeet G hunif hεb hεb' (by linarith only [hρ])
  have hr := card_neighbors_erase G v u A
  obtain ⟨R,hR,hRc⟩ := exists_subset_card_eq
    (show b+1 ≤ (neighborsIn G.Adj v (A.erase u)).card by omega)
  have hRA : R⊆A := hR.trans ((filter_subset _ _).trans (erase_subset _ _))
  have huR : u∉R := fun hm => (mem_erase.mp (mem_filter.mp (hR hm)).1).1 rfl
  refine odd_path_with_reserve G.Adj (fun h => G.symm.symm _ _ h) hdis hu hv hRA huR
    (fun x hx => G.symm.symm _ _ (mem_filter.mp (hR hx)).2) (by omega) hA hB hs ?_ ?_ ?_
  · have hh := card_neighbors_erase G u v B
    omega
  · have he : u∈A \ R := mem_sdiff.mpr ⟨hu,huR⟩
    rw [card_erase_of_mem he,card_sdiff_of_subset hRA,hRc]
    dsimp [threshold]
    omega
  · rw [card_erase_of_mem hv,← hbal]
    dsimp [threshold]
    omega

#print axioms uniform_pair_odd_path_on_pools
#print axioms uniform_pair_odd_path
end KiwiLean.Wave9_6
