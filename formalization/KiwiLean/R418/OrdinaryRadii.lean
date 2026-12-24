import KiwiLean.R418.CellularDecorationSeries

/-! The precise universal ordinary-series consequence of a group decomposition,
separated from the source of the decomposition. -/
namespace KiwiLean.R418
variable {α : Type*}

/-- Small colour alphabets include all ℕ-graded budgets needed at the Cameron endpoint. -/
def HasOrdinaryRadii (G : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ (T : Type) (w : T→ℕ), (∀t,0<w t) → ∀{z:ℝ}, 0<z → z<1 → Summable (fun t=>z^(w t)) →
    DecorationGraph.Series G w z

theorem CellularGenerated.hasOrdinaryRadii {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) : HasOrdinaryRadii G :=
  fun _ w p _ z z1 sum=>DecorationGraph.cellular_series C w p z.le z1 sum

end KiwiLean.R418
