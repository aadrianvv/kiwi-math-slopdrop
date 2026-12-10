module
public import KiwiLean.Wave39_8AggregateDefect
public import KiwiLean.Wave39_8CutEight
public import KiwiLean.Wave39_8Cycle

/-! The exact ordinary extremal number for a four-cycle on seventy vertices. -/
public section
namespace KiwiLean.Wave39_8
open Finset SimpleGraph

/-- The degree-eight complementary cut already excludes every surviving profile. -/
theorem no_surviving_profile : ¬ ∃ d : Profile, Survives d := by
  rintro ⟨d, hs⟩
  let L := low d 8
  let H := high d 9
  have hnum : L.card + H.card = 70 := by
    have h := high_card_cast d 8
    change (H.card : ℤ) = 70 - (L.card : ℤ) at h
    omega
  have hDL : degreeTotal d L ≤ 8*L.card := by
    have h := low_degreeTotal_cast d 8
    change (degreeTotal d L : ℤ) = 8*(L.card : ℤ) - (lowDeficit d 8 : ℤ) at h
    omega
  have hDH : 604 ≤ degreeTotal d H + 8*L.card := by
    have h := high_degreeTotal_cast hs 8
    change (degreeTotal d H : ℤ) = 604 - 8*(L.card : ℤ) + (lowDeficit d 8 : ℤ) at h
    omega
  have hnL : L.Nonempty := by
    by_contra hem
    have he : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    have hh : H.card = 70 := by simp [he] at hnum; omega
    have hb : 9 * H.card ≤ degreeTotal d H := by
      calc
        _ = ∑ _ ∈ H, 9 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    have htot : degreeTotal d H ≤ 604 := by
      calc
        _ ≤ ∑ i, d i := sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun _ _ _ => Nat.zero_le _)
        _ = _ := hs.sum
    omega
  have hnH : H.Nonempty := by
    by_contra hem
    have he : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    have hz : degreeTotal d H = 0 := by simp [he, degreeTotal]
    omega
  obtain ⟨e,hcut,_,_,heH,heL,_,_,hp,_⟩ := hs.complementCut 8 (by decide) (by decide) hnL hnH
  apply cut_eight_impossible (l := L.card) (h := H.card) (D := degreeTotal d H)
    (e := e) hnum (heL.trans hDL) heH hDH _ hp
  have hd := aggregate_cutDemand_eight_lower d hs
  change (cutDemand d 8 H).toNat ≤ e at hcut
  change 98 + 3*(L.card : ℤ) ≤ cutDemand d 8 H at hd
  omega

/-- The extremal number forbids a C₄ as a subgraph, allowing either diagonal. -/
theorem ex_70_C4 : extremalNumber 70 (cycleGraph 4) = 301 := by
  refine le_antisymm ?_ cycle_four_lower
  rw [← Fintype.card_fin 70, extremalNumber_le_iff]
  intro G _ hf
  exact c4_free_edge_upper_of_certificate no_surviving_profile G ((free_cycleGraph_four_iff _).mp hf)

#print axioms no_surviving_profile
#print axioms ex_70_C4
end KiwiLean.Wave39_8
