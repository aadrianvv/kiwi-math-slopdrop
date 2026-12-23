import KiwiLean.S0047.NarrowFullFamily
import KiwiLean.S0047.SignedBorderWidth
import KiwiLean.S0047.SignedWideHooks
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl

/-- All signed cyclic targets except rows, two-row shapes, the column, and
the single hook of width m, at the literal triangular degree of m. -/
def CyclicRegularLevel (m:ℕ):Prop :=
  ∀ μ:YoungDiagram, RegularCyclicShape m μ →
    ∀ t:Tableau (staircase m).card μ, ∀ p:Bool,HasSignedCyclic t p

theorem regular_lift {h:ℕ} (hm:8≤h) (A:CyclicRegularLevel h) (B:CyclicRegularLevel (h+1)):
    CyclicRegularLevel (h+2):=by
  intro μ g t
  by_cases w:μ.rowLen 0≤h+1
  · by_cases narrow:rowPrefix μ 4≤2*(h+2)-1
    · have ww:=YoungDiagram.mem_iff_lt_rowLen.mp g.2.1
      rw [prefix_four] at narrow
      exact NarrowGate.all_narrow_both (by omega) μ t (by omega) (by omega) narrow
    · exact wide_two_band hm t w (by omega) A
  · by_cases eq:μ.rowLen 0=h+2
    · exact matched_top_degree hm t eq g B A
    · by_cases s:(1,1)∈μ
      · exact wide_nonsingular_cut (by omega:9≤h+1) t (by omega) g.1 s B
      · exact wide_hook_cut (by omega:9≤h+1) t (by omega) g.1 s B

theorem regular_from_eight_nine (A:CyclicRegularLevel 8) (B:CyclicRegularLevel 9):
    ∀m:ℕ,8≤m→CyclicRegularLevel m:=by
  have P:∀i:ℕ,CyclicRegularLevel (8+i) ∧ CyclicRegularLevel (8+i+1):=by
    intro i
    induction i with
    | zero=>exact ⟨A,B⟩
    | succ i ih=>exact ⟨ih.2,regular_lift (h:=8+i) (by omega) ih.1 ih.2⟩
  intro m hm
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le hm
  exact (P i).1

theorem signed_ambient_of_regular_bases (A:CyclicRegularLevel 8) (B:CyclicRegularLevel 9) {m:ℕ}
    (hm:8≤m) {μ:YoungDiagram} (g:RegularCyclicShape m μ) (t:Tableau (staircase m).card μ)
    (p:Bool):0<signedMultiplicity (stairTableau m) t p:=by
  obtain ⟨f,hf⟩:=regular_from_eight_nine A B m hm μ g t p
  exact signedMultiplicity_of_cyclic t p f hf

#print axioms regular_lift
#print axioms regular_from_eight_nine
#print axioms signed_ambient_of_regular_bases
end
end KiwiLean.S0047.Cut
