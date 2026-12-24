import KiwiLean.R412.SearchForestGrowth

/-! A fixed host admits only finitely many combinatorial shapes. Each
shape has its own constant number of cells, nodes and scripts, so the
polynomial exponent is chosen as the maximum of the finite family,
never as a function of the input graph size. -/
set_option autoImplicit false
namespace KiwiLean.R412
namespace VisitGrowth
variable {α β : Type} [Fintype β] {s c : α→ℕ}
theorem finite_partition (tag:α→β)
    (H:∀b:β,VisitGrowth (fun i:{a:α//tag a=b}=>s i.1) (fun i=>c i.1)):
    VisitGrowth s c := by
  classical
  choose k hk using H
  refine ⟨Finset.univ.sup k,fun i=>?_⟩
  have P:=hk (tag i) ⟨i,rfl⟩
  exact P.trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ (tag i))))

#print axioms finite_partition
end VisitGrowth
end KiwiLean.R412
