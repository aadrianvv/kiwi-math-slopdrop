import KiwiLean.S0047.ColumnPacketFrequency
import KiwiLean.S0047.LargeBoundaryRemainder
import KiwiLean.S0047.TwoRowFiniteInputs
import KiwiLean.S0047.LargeWitness
/-! All two-row boundaries of every enlarged staircase are controlled by its actual
column-content projection. Only the two literal degree-ten split pairs remain as
finite inputs; there is no index- or radius-specific hypothesis. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns

private lemma remaining_positive (m b s : ℕ) (hm : 8≤m) (hs : 1≤s) :
    ∀ x∈remainingRows m b s, 0<x := by
  intro x hx
  simp only [remainingRows,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,
    List.mem_replicate,middleRows,List.mem_map] at hx
  rcases hx with (((h|h)|⟨k,_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩ <;> omega

theorem large_remainder_two_row (m b s j : ℕ) (hm : 8≤m) (hs : 1≤s)
    (hj : 2*j≤(largeRemainder m b s).card) :
    SomeSign (largeRemainder m b s) (twoRow (largeRemainder m b s).card j) := by
  let R := largeRemainder m b s
  let C := columnShape (remainingRows m b s)
  let a := canonicalTableau C (show C.card=R.card from (YoungDiagram.card_transpose C).symm)
  let t := canonicalTableau _ (twoRow_card hj)
  have hc : 0<R.card := by
    have H := largeRemainder_size m b s hm hs
    have N := staircase_card_double m
    obtain ⟨k,hm'⟩ := Nat.exists_eq_add_of_le hm
    have hh : 36≤(staircase m).card := by rw [hm'] at N ⊢; nlinarith
    change 0<(largeRemainder m b s).card
    omega
  have H := two_row_ordinary_of_packets hc a t (twoRow_height _ _) (fun k => by
    have H := largeRemainder_packet_bound m b s (k.val+1) hm hs (by omega)
    have E := (columnShape_rows_permutation _ (remaining_positive m b s hm hs)).count_eq (k.val+1)
    change (k.val+1)*C.transpose.rowLens.count (k.val+1) ≤ (twoRow (largeRemainder m b s).card j).rowLen 0
    rw [←E,twoRow_row]; simp; omega)
  obtain ⟨p,hp⟩ := SomeSign.of_ordinary a t H
  exact ⟨p,hp.source_transpose⟩

private lemma enlarged_cards (m b s : ℕ) (hm : 8≤m) (hs : 1≤s) :
    10+(largeRemainder m b s).card = (enlarged m b s (by omega) hs).card ∧
    16≤(largeRemainder m b s).card := by
  have h := largeRemainder_size m b s hm hs
  rw [enlarged_card]; refine ⟨h,?_⟩
  have N := staircase_card_double m
  obtain ⟨k,hm'⟩ := Nat.exists_eq_add_of_le hm
  have hh : 36≤(staircase m).card := by rw [hm'] at N ⊢; nlinarith
  omega

theorem enlarged_two_row_both (d₃ : Both (staircase 4) (twoRow 10 3)) (d₅ : Both (staircase 4) (twoRow 10 5))
    (m b s j : ℕ) (hm : 8≤m) (hs : 1≤s) (hj : 3≤j) (ht : 2*j≤(enlarged m b s (by omega) hs).card) :
    Both (enlarged m b s (by omega) hs) (twoRow (enlarged m b s (by omega) hs).card j) := by
  obtain ⟨hc,hr⟩ := enlarged_cards m b s hm hs
  let u := if j<5 then 3 else 5
  have hB : Both (staircase 4) (twoRow 10 u) := by unfold u; split <;> assumption
  have hu : 2*u≤10 := by dsimp [u]; split <;> omega
  have huj : u≤j := by dsimp [u]; split <;> omega
  have fit : 2*(j-u)≤(largeRemainder m b s).card := by dsimp [u]; split <;> omega
  have H := hB.vertical (large_remainder_two_row m b s (j-u) hm hs fit)
  rwa [largeRemainder_reconstruct m b s hm hs,twoRow_hAdd hu fit,hc,Nat.add_sub_of_le huj] at H

theorem enlarged_near_some (m b s j : ℕ) (hm : 8≤m) (hs : 1≤s) (hj : j≤2) :
    SomeSign (enlarged m b s (by omega) hs) (twoRow (enlarged m b s (by omega) hs).card j) := by
  have H : (staircase 4).card=10 := by rw [staircase_card]
  have hw := positive_twoRow 4 (by decide) j (by omega)
  rw [H] at hw
  have hA : SomeSign (staircase 4) (twoRow 10 j) := ⟨true,hw⟩
  have E := hA.vertical (large_remainder_two_row m b s 0 hm hs (by omega))
  rwa [largeRemainder_reconstruct m b s hm hs,twoRow_hAdd (by omega) (by omega),(enlarged_cards m b s hm hs).1,Nat.add_zero] at E

/-- Entire prescribed source in n≥65 on all targets of height at most two,
with both magnitudes in their correct physical exchange sectors. -/
theorem large_two_row_of_degree_ten
    (d : ∀ {μ : YoungDiagram} (t : Tableau 10 μ), μ.rowLens=[7,3] ∨ μ.rowLens=[5,5] →
      ∀ a : Tableau 10 (staircase 4), 0<signedMultiplicity a t true ∧ 0<signedMultiplicity a t false)
    (n : ℕ) (hn : 65≤n) {μ : YoungDiagram} (t : Tableau n μ) (hr : μ.colLen 0≤2) :
    0 < signedMultiplicity (largeTableau n hn) t true ∧
      (0 < signedMultiplicity (largeTableau n hn) t false ↔ 3≤μ.rowLen 1) := by
  let m := parityIndex n; let b := armRadius n/2; let s := 1+armRadius n%2
  have hm : 8≤m := by have := parityIndex_ge_ten hn; omega
  have hs : 1≤s := by dsimp [s]; omega
  have seed (j : ℕ) (e : j=3 ∨ j=5) : Both (staircase 4) (twoRow 10 j) := by
    let a := canonicalTableau _ (show (staircase 4).card=10 by rw [staircase_card])
    let t := canonicalTableau _ (twoRow_card (n:=10) (j:=j) (by omega))
    have R : (twoRow 10 j).rowLens=[7,3] ∨ (twoRow 10 j).rowLens=[5,5] := by
      rw [twoRow_rows (by omega) (by omega)]; rcases e with rfl|rfl <;> decide
    obtain ⟨hp,hn⟩ := d t R a
    intro p; cases p
    · exact Occurs.from_one a t hn
    · exact Occurs.from_one a t hp
  have hμ : μ.card=n := by simpa using (Fintype.card_congr t).symm
  have hL : (enlarged m b s (by omega) hs).card=n := largeDiagram_card n hn
  have ht := rowPrefix_eq_card μ hr
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at ht
  have H := μ.rowLen_anti 0 1 (by decide)
  have he : μ = twoRow (enlarged m b s (by omega) hs).card (μ.rowLen 1) :=
    (twoRow_shape hr).trans (congrArg (fun z=>twoRow z (μ.rowLen 1)) (hμ.trans hL.symm))
  by_cases hj : 3≤μ.rowLen 1
  · have z := enlarged_two_row_both (seed 3 (Or.inl rfl)) (seed 5 (Or.inr rfl)) m b s _ hm hs hj (by omega)
    rw [←he] at z
    exact ⟨(z true).2 n _ t,⟨fun _ => hj,fun _ => (z false).2 n _ t⟩⟩
  · have hnz : μ.colLen 0 ≠ 0 := by
      intro h; have q := rowPrefix_eq_card μ (k:=0) (by omega)
      simp [rowPrefix,hμ] at q; omega
    have z := enlarged_near_some m b s (μ.rowLen 1) hm hs (by omega)
    rw [←he] at z; obtain ⟨p,hp⟩ := z
    have hh := hp.2 n (largeTableau n hn) t
    have hzero := exterior_near_rows_eq_zero (by omega : 0<n) (largeTableau n hn) t
      (show μ.colLen 0=1 ∨ μ.colLen 0=2 ∧ μ.rowLen 1≤2 by omega)
    have Hfalse : ¬ 0 < signedMultiplicity (largeTableau n hn) t false := by rw [hzero]; omega
    have Htrue : 0 < signedMultiplicity (largeTableau n hn) t true := by
      cases p with
      | false => exact False.elim (Hfalse hh)
      | true => exact hh
    exact ⟨Htrue,iff_of_false Hfalse hj⟩

#print axioms large_two_row_of_degree_ten
end
end KiwiLean.S0047.Shape
