import KiwiLean.S0047.LargeWitness
import KiwiLean.S0047.SignedShapeSemigroup
import OAI.RepresentationTheory.Saxl.PositionSplit
namespace KiwiLean.S0047
open OAI.Saxl
noncomputable section

/-- The witness in the all-degree manuscript is literally the ordinary
staircase when the parity-compatible index uses up the whole degree. -/
theorem largeDiagram_zero_radius (n:ℕ) (hn:65≤n) (zero:armRadius n=0) :
    largeDiagram n hn=staircase (parityIndex n) :=by
  have H:=parityIndex_ge_ten hn
  apply SetLike.ext;rintro ⟨i,j⟩
  rw [YoungDiagram.mem_iff_lt_colLen,YoungDiagram.mem_iff_lt_colLen,largeDiagram_cols,staircase_colLen,zero]
  simp only [Nat.zero_div,Nat.zero_mod,Nat.add_zero]
  unfold enlargedHeight; split_ifs <;> omega

theorem rebase_optimal {n d:ℕ} {a b:YoungDiagram} (eq:b=a) (hn:10≤d)
    (s:Tableau n a) (H:OptimalSplitSource s) (u:Tableau d b) : OptimalSplitSource u :=by
  subst b
  apply (optimal_iff_double_required hn u H.self_conjugate).mpr
  intro μ t req
  have ht:μ.card=d:=by simpa using (Fintype.card_congr t).symm
  have hu:a.card=d:=by simpa using (Fintype.card_congr u).symm
  have hs:a.card=n:=by simpa using (Fintype.card_congr s).symm
  let t':=canonicalTableau μ (ht.trans (hu.symm.trans hs))
  obtain ⟨l,r⟩:=H.double_required μ t' req
  exact ⟨(Shape.Occurs.from_one s t' l).2 d u t,(Shape.Occurs.from_one s t' r).2 d u t⟩
end
end KiwiLean.S0047
