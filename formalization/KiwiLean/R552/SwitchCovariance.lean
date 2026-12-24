import KiwiLean.R552.SwitchEnergy
import KiwiLean.R552.GibbsInsertion

/-!
# A switch inequality without a random pairing

For every finite graph and every reserve S, give each admissible switch
the signed weight σ(a)−σ(b). The score is the sum over all selected
switches. Deleting the selected edge and exchanging orientations computes
twice the covariance with any test. Applying this identity to the
vacant sum and the score gives the desired second-moment bound.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (σ : V → ℝ)

lemma selected_mean (x : ℝ) (F : Test V) (a b z : V) :
    gibbsMean G x (selected G S σ F a b z) = x * gibbsMean G x (inserted G S σ F a b z) := by
  by_cases he : eligible G S a b z
  · rcases he with ⟨_,hb,hz,hab,haz,hbz⟩
    let f : Test V := fun M =>
      if S ⊆ free M ∧ a ∈ free M then delta G S σ a b z * F M else 0
    refine (gibbsMean_insert G hbz x f).trans ?_
    apply congrArg (fun t => x * gibbsMean G x t)
    funext M
    have hs : S ⊆ free (insert s(b,z) M) ↔ S ⊆ free M := by
      rw [free_insert]
      refine ⟨fun h => h.trans sdiff_subset,fun h v hv => mem_sdiff.mpr ⟨h hv,?_⟩⟩
      simp only [Sym2.mem_toFinset,Sym2.mem_iff]
      exact fun he => he.elim (fun h => hb (h ▸ hv)) (fun h => hz (h ▸ hv))
    have ha : a ∈ free (insert s(b,z) M) ↔ a ∈ free M := by
      simp [free_insert,Sym2.mem_iff,hab,haz.ne]
    simp only [f,inserted,hs,ha,base]
    split_ifs <;> first | rfl | tauto
  · simp [selected,inserted,delta,he,gibbsMean]

lemma covariance (x : ℝ) (F : Test V) :
    2 * gibbsMean G x (onFree S (fun M => score (delta G S σ) M * F M)) =
      x * gibbsMean G x (triple (movement G S σ F)) := by
  have he : triple (movement G S σ F) = fun M => 2 * triple (inserted G S σ F) M :=
    funext (paired_sum G S σ F)
  rw [expansion,he,mean_mul,triple_mean,triple_mean]
  simp only [selected_mean,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem switch_inequality [Nonempty V] {x : ℝ} (hx : 0 ≤ x)
    (hb : ∀ a b, |σ a - σ b| ≤ 2) (hs : ∀ a b, |σ a - σ b| ≤ (σ a - σ b)^2) :
    x * gibbsMean G x (triple (energy G S σ)) ≤
      (48 * Fintype.card V) * gibbsMean G x (onFree S (fun M => (vacantSum σ M)^2)) := by
  have hK : 0 < 24 * (Fintype.card V : ℝ) := by positivity
  have hy := covariance G S σ x (vacantSum σ)
  rw [movement_vacancies] at hy
  rw [show (48 : ℝ) * Fintype.card V = 2 * (24 * Fintype.card V) by ring]
  refine score_inequality G hx hK hy ?_
  rw [covariance,mul_left_comm _ x,← mean_mul G x (24 * Fintype.card V)]
  refine mul_le_mul_of_nonneg_left (mean_le G hx ?_) hx
  intro M hM
  simp only [triple,mul_sum]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
    sum_le_sum fun z _ => movement_score G S σ hb hs hM a b z

#print axioms covariance
#print axioms switch_inequality
end KiwiLean.R552.Switch
