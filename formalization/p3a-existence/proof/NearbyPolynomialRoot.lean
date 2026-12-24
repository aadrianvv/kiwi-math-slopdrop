import PolynomialCircleBound
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators Topology

/-- A fixed-degree polynomial with value too small at z has a root nearby.
This is the root-persistence estimate needed for an open family of slices,
without requiring a continuity theorem for an ordering of the roots. -/
theorem root_near_of_small_eval (P : ℂ[X]) (z : ℂ) (ε : ℝ) (hε : 0≤ε)
    (h : ‖P.eval z‖ < ‖P.leadingCoeff‖ * ε^P.natDegree) :
    ∃ a : ℂ, P.IsRoot a ∧ ‖z-a‖<ε := by
  classical
  by_contra! hroot
  have hn : P≠0 := by
    intro he
    simp [he] at h
  have hsep (a : ℂ) (ha : a∈P.roots) : ε≤‖z-a‖ := hroot a ((mem_roots hn).mp ha)
  have hlo : ‖P.leadingCoeff‖ * ε^P.natDegree≤‖P.eval z‖ := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots z,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [(IsAlgClosed.splits P).natDegree_eq_card_roots]
    have hprod (M : Multiset ℂ) (hM : ∀ a∈M,ε≤‖z-a‖) :
        ε^M.card≤‖(M.map (fun x => z-x)).prod‖ := by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ih =>
        rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
        exact mul_le_mul (hM a (Multiset.mem_cons_self _ _))
          (ih (fun b hb => hM b (Multiset.mem_cons_of_mem hb))) (pow_nonneg hε _) (norm_nonneg _)
    exact hprod P.roots hsep
  exact (not_lt_of_ge hlo) h

/-- A root in an open disk persists under any continuous family of
nonvanishing leading coefficients and fixed degrees. -/
theorem eventually_family_has_near_root {T : Type*} [TopologicalSpace T]
    (P : T→ℂ[X]) (t₀ : T) (z : ℂ) (hroot : (P t₀).IsRoot z)
    (ε : ℝ) (hε : 0<ε)
    (hEval : ContinuousAt (fun t => (P t).eval z) t₀)
    (hLeading : ContinuousAt (fun t => (P t).leadingCoeff) t₀)
    (hN : (P t₀).leadingCoeff≠0)
    (hdeg : ∀ᶠ t in nhds t₀,(P t).natDegree=(P t₀).natDegree) :
    ∀ᶠ t in nhds t₀, ∃ a, (P t).IsRoot a ∧ ‖z-a‖<ε := by
  have hf : ContinuousAt (fun t => ‖(P t).eval z‖) t₀ := hEval.norm
  have hg : ContinuousAt (fun t => ‖(P t).leadingCoeff‖*ε^(P t₀).natDegree) t₀ :=
    hLeading.norm.mul continuousAt_const
  have hlt : ‖(P t₀).eval z‖ < ‖(P t₀).leadingCoeff‖*ε^(P t₀).natDegree := by
    rw [show (P t₀).eval z=0 from hroot,norm_zero]
    exact mul_pos (norm_pos_iff.mpr hN) (pow_pos hε _)
  filter_upwards [hf.eventually_lt hg hlt,hdeg] with t ht hd
  refine root_near_of_small_eval (P t) z ε hε.le ?_
  rwa [hd]

#print axioms eventually_family_has_near_root
end KiwiLean.P3a
