import KiwiLean.R552.SwitchFlags

/-!
# Pointwise energy and bounded change on opposite switches

For the statistic summing σ over free vertices, the movement of a flag is
exactly its nonnegative energy. For the score itself the movement is at
most 24 n times the same energy, using only the gap between distinct σ.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (σ : V → ℝ)

def vacantSum : Test V := fun M => ∑ a ∈ free M, σ a

def energy (a b z : V) : Test V := fun M =>
  if base S a b z M then (delta G S σ a b z)^2 else 0

omit [DecidableRel G.Adj] in
lemma vacantSum_insert {b z : V} {M : Finset (Sym2 V)}
    (hbz : G.Adj b z) (hb : b ∈ free M) (hz : z ∈ free M) :
    vacantSum σ (insert s(b,z) M) = vacantSum σ M - (σ b + σ z) := by
  have he : s(b,z).toFinset = {b,z} := by ext; simp [Sym2.mem_iff]
  have hs : ({b,z} : Finset V) ⊆ free M := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  rw [vacantSum, free_insert, he, sum_sdiff_eq_sub hs, sum_pair hbz.ne]
  rfl

theorem movement_vacancies :
    movement G S σ (vacantSum σ) = energy G S σ := by
  funext a b z M
  by_cases h : base S a b z M
  · rcases h with ⟨hl,ha,hb,hz⟩
    have hu : base S a b z M := ⟨hl,ha,hb,hz⟩
    by_cases he : eligible G S a b z
    · simp only [movement, energy, ite_eq_left hu, delta, ite_eq_left he]
      rw [vacantSum_insert G σ he.2.2.2.2.2 hb hz, vacantSum_insert G σ he.2.2.2.2.1 ha hz]
      ring
    · simp [movement,energy,delta,he]
  · simp [movement,energy,h]

theorem movement_score (hb : ∀ a b, |σ a - σ b| ≤ 2)
    (hs : ∀ a b, |σ a - σ b| ≤ (σ a - σ b)^2)
    {M : Finset (Sym2 V)} (hM : IsMatching G M) (a b z : V) :
    movement G S σ (score (delta G S σ)) a b z M ≤
      (24 * Fintype.card V) * energy G S σ a b z M := by
  by_cases h : base S a b z M
  · by_cases he : eligible G S a b z
    · have h1 : Insertable G M s(b,z) := insertable_mk.mpr ⟨he.2.2.2.2.2,h.2.2.1,h.2.2.2⟩
      have h2 : Insertable G M s(a,z) := insertable_mk.mpr ⟨he.2.2.2.2.1,h.2.1,h.2.2.2⟩
      simp only [movement, energy, ite_eq_left h]
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, mul_comm (24 * _)]
      refine mul_le_mul ?_ (score_change (delta_bound G S σ hb) hM h1 h2) (abs_nonneg _) (sq_nonneg _)
      rw [delta,ite_eq_left he]
      exact hs _ _
    · simp [movement,energy,delta,he]
  · simp [movement,energy,h]

#print axioms movement_vacancies
#print axioms movement_score
end KiwiLean.R552.Switch
