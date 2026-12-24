import KiwiLean.S0047.FourRowProfiles
import KiwiLean.S0047.FourRowRemainders
/-! All targets of heights three and four are reached by genuine semigroup
maps in both eigenspaces, for every degree n≥65, using just two small source
shapes. The choice of seed is verified for every possible four-row partition. -/
namespace KiwiLean.S0047.Shape
noncomputable section
open OAI.Saxl OAI.Saxl.Columns FourProfile

theorem large_three_four_of_seeds (H : ∀ T : Seed, Both (smallSeed T.useFour) T.prof.shape)
    (n : ℕ) (hn : 65≤n) {μ : YoungDiagram} (t : Tableau n μ) (hr : μ.colLen 0≤4) (hh : 3≤μ.colLen 0) :
    0 < signedMultiplicity (largeTableau n hn) t true ∧ 0 < signedMultiplicity (largeTableau n hn) t false := by
  let m := parityIndex n; let b := armRadius n/2; let s := 1+armRadius n%2
  have hm : 10≤m := parityIndex_ge_ten hn
  have hs : 1≤s := by dsimp [s]; omega
  have hs' : s≤2 := by dsimp [s]; omega
  have hb : 4*b≤3*m+5 := by
    obtain ⟨O,E⟩ := index_radius_window hn
    dsimp [b,m]; by_cases h : parityIndex n%2=1
    · have hO := O h; omega
    · have hE := E (by omega); omega
  let p := ofDiagram μ
  have he : p.shape=μ := ofDiagram_shape μ hr
  have hμ : μ.card=n := by simpa using (Fintype.card_congr t).symm
  have hn' : 65≤p.weight := by rw [←p.card,he,hμ]; exact hn
  obtain ⟨T,hT⟩ := contains_seed p hn' (ofDiagram_high μ hh)
  let f := T.useFour
  have hS : (smallSeed f).card = T.prof.shape.card := (H T true).1
  have eq := congrArg YoungDiagram.card (low_reconstruct f m b s hm hs)
  rw [vAdd_card] at eq
  have hL : (enlarged m b s (by omega) hs).card=n := largeDiagram_card n hn
  have hc := T.prof.card_rem p hT
  rw [he,hμ] at hc
  have hR : (p.rem T.prof).shape.card=(lowResidual f m b s).card := by omega
  have Z := (H T).vertical (low_residual_all f m b s hm hs hs' hb _ hR (p.rem T.prof).height)
  rw [low_reconstruct _ _ _ _ hm hs,T.prof.add_rem p hT,he] at Z
  exact ⟨(Z true).2 n _ t,(Z false).2 n _ t⟩

private lemma smallSeed_642_rows : (smallSeed false).rowLens=[6,4,2] := by
  change (columnShape [6,4,2]).transpose.rowLens=_
  rw [columnShape_cols]
  have hp := positiveSorted_perm [6,4,2]
  change ([6,4,2] : List ℕ).Perm (positiveSorted [6,4,2]) at hp
  exact hp.symm.eq_of_pairwise' (positiveSorted_sorted _).pairwise (by decide : ([6,4,2] : List ℕ).Pairwise (· ≥ ·))

/-- Only three double types of ρ4, two of [6,4,2], are consumed. -/
theorem finite_four_rows
    (c₄ : ∀ {μ : YoungDiagram} (t : Tableau 10 μ),
      μ.rowLens=[5,5] ∨ μ.rowLens=[8,1,1] ∨ μ.rowLens=[7,1,1,1] →
      ∀ a : Tableau 10 (staircase 4), 0<signedMultiplicity a t true ∧ 0<signedMultiplicity a t false)
    (c₁₂ : ∀ {α μ : YoungDiagram} (a : Tableau 12 α) (t : Tableau 12 μ), α.rowLens=[6,4,2] →
      μ.rowLens=[4,4,4] ∨ μ.rowLens=[3,3,3,3] →
      0<signedMultiplicity a t true ∧ 0<signedMultiplicity a t false) :
    ∀ T : Seed, Both (smallSeed T.useFour) T.prof.shape := by
  intro T
  have fam₄ (h : T.useFour=true)
      (D : T.prof.shape.rowLens=[5,5] ∨ T.prof.shape.rowLens=[8,1,1] ∨ T.prof.shape.rowLens=[7,1,1,1])
      (hn : T.prof.weight=10) : Both (smallSeed T.useFour) T.prof.shape := by
    rw [h,smallSeed_four]
    let a := canonicalTableau _ (show (staircase 4).card=10 by rw [staircase_card])
    let t := canonicalTableau _ (T.prof.card.trans hn)
    obtain ⟨hp,hm⟩ := c₄ t D a
    intro p; cases p
    · exact Occurs.from_one a t hm
    · exact Occurs.from_one a t hp
  have fam₁₂ (h : T.useFour=false)
      (D : T.prof.shape.rowLens=[4,4,4] ∨ T.prof.shape.rowLens=[3,3,3,3]) (hn : T.prof.weight=12) :
      Both (smallSeed T.useFour) T.prof.shape := by
    rw [h]
    let a := canonicalTableau _ (show (smallSeed false).card=12 from smallSeed_card false)
    let t := canonicalTableau _ (T.prof.card.trans hn)
    obtain ⟨hp,hm⟩ := c₁₂ a t smallSeed_642_rows D
    intro p; cases p
    · exact Occurs.from_one a t hm
    · exact Occurs.from_one a t hp
  cases T with
  | rect3 => exact fam₁₂ rfl (Or.inl (seed_rows .rect3)) rfl
  | rect4 => exact fam₁₂ rfl (Or.inr (seed_rows .rect4)) rfl
  | two => exact fam₄ rfl (Or.inl (seed_rows .two)) rfl
  | hook3 => exact fam₄ rfl (Or.inr (Or.inl (seed_rows .hook3))) rfl
  | hook4 => exact fam₄ rfl (Or.inr (Or.inr (seed_rows .hook4))) rfl

#print axioms large_three_four_of_seeds
#print axioms finite_four_rows
end
end KiwiLean.S0047.Shape
