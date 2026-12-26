import KiwiLean.S0003.JointRates

/-! A single extra vacancy suffices for the near estimate. In particular
one need not count all larger connected clusters. Representatives at
the inner separation scale exclude one another deterministically. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]

namespace Experiment
variable (E : Experiment α Ω)

lemma extra_site {G : Mesh α} {A : α → Set Ω} (h : E.Survey G A)
    {k : ℕ} {s : Finset α} (hs : s ∈ E.grid.layer k) {j : α} (hj : j ∈ E.grid.fringe s)
    {B : ℝ} (hb : 0 ≤ B)
    (bound : G.Apart (insert j s) → E.law.real (joint A (insert j s)) ≤ B) :
    E.law.real (joint E.event (insert j s)) ≤ B := by
  have sub : insert j s ⊆ E.grid.sites :=
    Finset.insert_subset (Finset.mem_inter.mp (Finset.mem_sdiff.mp hj).1).2
      (E.grid.layer_mem.mp hs).1.1
  have J : joint E.event (insert j s) = joint (G.keep A) (insert j s) := by
    unfold joint
    apply iInter_congr
    intro i
    apply iInter_congr
    intro hi
    exact h.test i (sub hi)
  rw [J]
  by_cases e : G.Apart (insert j s)
  · exact (measureReal_mono (G.kept_subset A _)).trans (bound e)
  have empty : joint (G.keep A) (insert j s) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hw => e (G.survivors (sub.trans h.subset) hw)
  rw [empty,measureReal_empty]
  exact hb

lemma discarded {G : Mesh α} {A : α → Set Ω} {r : ℝ}
    (upper : ∀ i ∈ G.sites \ E.grid.sites, E.law.real (A i) ≤ r) :
    0 ≤ E.bill G A ∧ E.bill G A ≤ ((G.sites \ E.grid.sites).card:ℝ) * r := by
  refine ⟨Finset.sum_nonneg fun _ _ => measureReal_nonneg,?_⟩
  apply (Finset.sum_le_sum upper).trans
  rw [Finset.sum_const,nsmul_eq_mul]

end Experiment
end KiwiLean.S0003
