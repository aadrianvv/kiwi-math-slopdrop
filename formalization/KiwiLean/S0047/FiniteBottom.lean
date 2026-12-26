import KiwiLean.S0047.StaircaseFourAll
import KiwiLean.S0047.FinitePref11Complete
import KiwiLean.S0047.FiniteTwelveClosed
import KiwiLean.S0047.FiniteThirteenClosed
import KiwiLean.S0047.FiniteFourteenClosed
import KiwiLean.S0047.FiniteRouteInduction

/-! The fixed small witnesses at degrees 10–14 complete the lower
end of the reduction. The remaining test is confined to active
degrees above the certified initial interval. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl YoungDiagram Shape

theorem bottom (i : Fin 55) (hi : i.val < 5) : Solved i := by
  have E : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl
  · exact degree_ten_optimal_split_square
  · exact degree_11_optimal_split_square
  · exact Twelve.degree_twelve_optimal
  · exact Thirteen.degree_thirteen_optimal
  · exact Fourteen.degree_fourteen_optimal

theorem from_bottom (later : ∀ n : ℕ, 15 ≤ n → Goal n)
    (n : ℕ) (hn : 10 ≤ n) : Goal n := by
  by_cases large : 15 ≤ n
  · exact later n large
  let i : Fin 55 := ⟨n-10,by omega⟩
  have eq : i.val+10 = n := Nat.sub_add_cancel hn
  rw [←eq]
  exact ⟨_,_,bottom i (by omega) (canonicalTableau _ (finiteSource_card i))⟩

theorem initial_interval (n : ℕ) (hn : 10 ≤ n) (up : n ≤ 24) : Goal n := by
  let i : Fin 55 := ⟨n-10,by omega⟩
  have eq : i.val+10 = n := Nat.sub_add_cancel hn
  have H : Solved i := by
    by_cases small : i.val < 5
    · exact bottom i small
    exact base24 i (by omega) (by omega)
  rw [←eq]
  exact ⟨_,_,H (canonicalTableau _ (finiteSource_card i))⟩

theorem from_display_all (rest : RouteResidual 14 listedSix)
    (n : ℕ) (hn : 10 ≤ n) : Goal n :=
  from_bottom (from_routes_twenty_four rest) n hn

#print axioms initial_interval
#print axioms from_display_all
end
end KiwiLean.S0047.FiniteCore
