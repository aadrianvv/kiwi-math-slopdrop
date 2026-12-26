import KiwiLean.S0047.FiniteSixtyOneSource

/-! Small radii at staircase index ten. The same seeds as for the
large-degree boundary suffice here because the capacity test for
the seeds already succeeds at total size 55. -/
namespace KiwiLean.S0047.FiniteCore.Radius
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Shape.FourProfile
open ColumnLR ShortTail
set_option maxHeartbeats 1500000

def witness (r : ℕ) := enlarged 10 (r/2) (1+r%2) (by decide) (by omega)

theorem weight (r : ℕ) : (witness r).card = 55+2*r := by
  rw [witness,enlarged_card,staircase_card]
  omega

theorem two {μ : YoungDiagram} {r : ℕ} (size : μ.card = 55+2*r)
    (req : ExteriorRequired μ) (hr : μ.colLen 0 ≤ 2) : Both (witness r) μ := by
  have seed (j : ℕ) (e : j = 3 ∨ j = 5) : Both (staircase 4) (twoRow 10 j) := by
    let a := canonicalTableau _ (show (staircase 4).card = 10 by rw [staircase_card])
    let t := canonicalTableau _ (twoRow_card (n:=10) (j:=j) (by omega))
    have R : (twoRow 10 j).rowLens = [7,3] ∨ (twoRow 10 j).rowLens = [5,5] := by
      rw [twoRow_rows (by omega) (by omega)]
      rcases e with rfl|rfl <;> decide
    obtain ⟨hp,hn⟩ := staircase_four_two_row_signed t R a
    intro p
    cases p
    · exact Occurs.from_one a t hn
    · exact Occurs.from_one a t hp
  have ht := rowPrefix_eq_card μ hr
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at ht
  have H := μ.rowLen_anti 0 1 (by decide)
  have he : μ = twoRow (witness r).card (μ.rowLen 1) :=
    (twoRow_shape hr).trans (congrArg (fun z => twoRow z (μ.rowLen 1)) (size.trans (weight r).symm))
  have pos : 0 < μ.colLen 0 := by
    by_contra! h
    have z := rowPrefix_eq_card μ (k:=0) (by omega)
    simp [rowPrefix,size] at z
    omega
  have lower : 3 ≤ μ.rowLen 1 := by unfold ExteriorRequired at req;omega
  have fit : 2*μ.rowLen 1 ≤ (witness r).card := by rw [weight];omega
  rw [he]
  exact enlarged_two_row_both (seed 3 (Or.inl rfl)) (seed 5 (Or.inr rfl))
    10 (r/2) (1+r%2) _ (by decide) (by omega) lower fit

private theorem seed_fit (p : FourProfile) (h : 55 ≤ p.weight) (ht : 0 < p.c+p.d) :
    ∃ T : Seed, T.prof.fits p := by
  unfold FourProfile.weight at h
  by_cases c : 4 ≤ p.c
  · exact ⟨.rect3,by simp [Seed.prof,fits,c]⟩
  by_cases d : 3 ≤ p.d
  · exact ⟨.rect4,by simp [Seed.prof,fits,d]⟩
  by_cases b : 5 ≤ p.b
  · exact ⟨.two,by simp [Seed.prof,fits,b]⟩
  by_cases k : 0 < p.c
  · exact ⟨.hook3,by simp only [Seed.prof,fits,zero_le,and_true,true_and];omega⟩
  · exact ⟨.hook4,by simp only [Seed.prof,fits,zero_le,true_and];omega⟩

theorem four {μ : YoungDiagram} {r : ℕ} (size : μ.card = 55+2*r) (ru : r ≤ 4)
    (hh : 3 ≤ μ.colLen 0) (hr : μ.colLen 0 ≤ 4) : Both (witness r) μ := by
  have H := finite_four_rows (fun {ν} t hl a => by
    have H := staircase_four_signed_spectrum t a
    have E : ν.rowLens ∉ exteriorExceptionsTen := by
      rcases hl with e|e|e <;> rw [e] <;> decide
    simpa only [ite_eq_right E] using H) (fun a t ha hl => by
      rcases hl with e|e
      · obtain ⟨hp,hm⟩ := rectangle_twelve_three_signed a t ha e;omega
      · obtain ⟨hp,hm⟩ := rectangle_twelve_four_signed a t ha e;omega)
  let p := ofDiagram μ
  have he : p.shape = μ := ofDiagram_shape μ hr
  have big : 55 ≤ p.weight := by rw [←p.card,he,size];omega
  obtain ⟨T,hT⟩ := seed_fit p big (ofDiagram_high μ hh)
  let f := T.useFour
  have hS : (smallSeed f).card = T.prof.shape.card := (H T true).1
  have eq := congrArg YoungDiagram.card (low_reconstruct f 10 (r/2) (1+r%2) (by decide) (by omega))
  rw [vAdd_card] at eq
  have hL : (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)).card = 55+2*r := weight r
  have hc := T.prof.card_rem p hT
  rw [he,size] at hc
  have hR : (p.rem T.prof).shape.card = (lowResidual f 10 (r/2) (1+r%2)).card := by omega
  have Z := (H T).vertical (low_residual_all f 10 (r/2) (1+r%2) (by decide) (by omega)
    (by omega) (by omega) _ hR (p.rem T.prof).height)
  rw [low_reconstruct _ _ _ _ (by decide) (by omega),T.prof.add_rem p hT,he] at Z
  exact Z

theorem low {μ : YoungDiagram} {r : ℕ} (size : μ.card = 55+2*r) (rp : 1 ≤ r) (ru : r ≤ 4)
    (height : 5 ≤ μ.colLen 0) (lower : 2 ≤ μ.rowLen 0) (fit : μ.rowLen 0 ≤ 18)
    (small : rowPrefix μ 4 ≤ 23) : Both (witness r) μ := by
  have A : μ.card = (staircase 10).card+2*r := by rw [staircase_card,size]
  have low : (μ.rowLens.take 4).sum ≤ 2*10+3 := by rw [sum_take_rows];exact small
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le height
  let l := (List.range k).map (fun i => μ.rowLen (5+i))
  have rows : μ.rowLens = μ.rowLen 0::μ.rowLen 1::μ.rowLen 2::μ.rowLen 3::μ.rowLen 4::l := by
    unfold YoungDiagram.rowLens
    rw [E,List.range_add,List.map_append,List.map_map]
    rfl
  have pos : 0 < μ.rowLen 4 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : 4 < μ.colLen 0))
  by_cases narrow : μ.rowLen 0 ≤ 5
  · have budget := deep_narrow_budget (m:=10) (r:=r) (by decide) (by omega) (by omega)
      lower narrow (by omega)
    exact both_of_deep_narrow_rows μ (_::_::_::l) (by decide) rp budget A lower narrow rows rfl
  exact both_of_intermediate_four_rows μ (m:=10) (r:=r) ⟨le_rfl,by decide⟩
    rp (by omega) (by omega) A low l rows (by omega) fit pos

#print axioms two
#print axioms four
#print axioms low
end
end KiwiLean.S0047.FiniteCore.Radius
