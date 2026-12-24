import KiwiLean.R400.FixedCountUnitBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Actual limit preserves one zero and two ones, with multiplicity

Take one holomorphic subsequence for the original function, both
analytic factors, their reciprocals, and the three (constant in z)
marks. The factor identities and reciprocal products then pass to
the limit as ordinary algebra. The factor never vanishes because
its reciprocal survived in the same subsequence; the two 1-points
are not presumed still distinct.
-/

namespace KiwiLean.R400.FixedCountFactorLimit

open Complex Set Metric Filter
open scoped Topology
open FixedMarkedFactorization FixedCountAnalyticLimit FixedCountUnitBounds

noncomputable section

theorem exists_factor_limit_of_fixed_count_sequence {R : ℝ}
    (large : 39<R) (F : ℕ→ℂ→ℂ) (a b c : ℕ→ℂ)
    (marks : ∀ n, MarkedData R (F n) (a n) (b n) (c n)) :
    ∃ (s : ℕ→ℕ) (g U V : ℂ→ℂ) (a₀ b₀ c₀ : ℂ),
      StrictMono s ∧ Tendsto (a ∘ s) atTop (nhds a₀) ∧
      Tendsto (b ∘ s) atTop (nhds b₀) ∧ Tendsto (c ∘ s) atTop (nhds c₀) ∧
      ‖a₀‖≤1 ∧ ‖b₀‖≤1 ∧ ‖c₀‖≤1 ∧ AnalyticOnNhd ℂ g (ball (0:ℂ) R) ∧
      SeparatedFactors R g a₀ b₀ c₀ U V := by
  classical
  have fac (n : ℕ) : ∃ U V, SeparatedFactors R (F n) (a n) (b n) (c n) U V :=
    exists_separated_mark_factors (marks n)
  choose U V factors using fac
  let P : ℕ→ℂ→(Fin 8→ℂ) := fun n z =>
    ![F n z,U n z,V n z,(U n z)⁻¹,(V n z)⁻¹,a n,b n,c n]
  have pa (n : ℕ) : AnalyticOnNhd ℂ (P n) (ball (0:ℂ) R) := by
    intro z hz
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact (marks n).analytic z hz
    · exact (factors n).UAnalytic z hz
    · exact (factors n).VAnalytic z hz
    · exact ((factors n).UAnalytic z hz).inv ((factors n).UNotZero z hz)
    · exact ((factors n).VAnalytic z hz).inv ((factors n).VNotZero z hz)
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
  have pb (r : ℝ) (rp : 0<r) (rR : r<R) :
      ∃ M : ℝ, 0≤M ∧ ∀ n z, z∈closedBall (0:ℂ) r → ‖P n z‖≤M := by
    obtain ⟨M,Mp,base⟩ := uniform_fixed_count_closedBall_bound large rp rR
    obtain ⟨N,_,other⟩ := uniform_fixed_count_unit_factors_bound large rp rR
    let H := max M (max N 1)
    have Hp : 0≤H := Mp.trans (le_max_left _ _)
    refine ⟨H,Hp,?_⟩
    intro n z hz
    apply (pi_norm_le_iff_of_nonneg (x:=P n z) Hp).2
    intro i
    have leM : M≤H := le_max_left _ _
    have leN : N≤H := (le_max_left _ _).trans (le_max_right _ _)
    have leOne : 1≤H := (le_max_right _ _).trans (le_max_right _ _)
    have h := other (marks n) (factors n) z hz
    fin_cases i
    · exact (base (marks n) z hz).trans leM
    · exact h.1.trans leN
    · exact h.2.1.trans leN
    · exact h.2.2.1.trans leN
    · exact h.2.2.2.trans leN
    · exact (marks n).markA.trans leOne
    · exact (marks n).markB.trans leOne
    · exact (marks n).markC.trans leOne
  obtain ⟨s,G,sMono,Ganalytic,limit⟩ := exists_analytic_subsequence_of_local_disk_bounds P pa pb
  let g := fun z => G z 0
  let u := fun z => G z 1
  let v := fun z => G z 2
  let a₀ := G 0 5
  let b₀ := G 0 6
  let c₀ := G 0 7
  have zeroIn : (0:ℂ)∈ball (0:ℂ) R := mem_ball_self (by linarith)
  have coord (i : Fin 8) (z : ℂ) (hz : z∈ball (0:ℂ) R) :
      Tendsto (fun n => P (s n) z i) atTop (nhds (G z i)) :=
    (continuous_apply i).continuousAt.tendsto.comp (limit.tendsto_at hz)
  have aan : Tendsto (a ∘ s) atTop (nhds a₀) := coord 5 0 zeroIn
  have bbn : Tendsto (b ∘ s) atTop (nhds b₀) := coord 6 0 zeroIn
  have ccn : Tendsto (c ∘ s) atTop (nhds c₀) := coord 7 0 zeroIn
  have normA : ‖a₀‖≤1 := le_of_tendsto aan.norm (.of_forall fun n => (marks (s n)).markA)
  have normB : ‖b₀‖≤1 := le_of_tendsto bbn.norm (.of_forall fun n => (marks (s n)).markB)
  have normC : ‖c₀‖≤1 := le_of_tendsto ccn.norm (.of_forall fun n => (marks (s n)).markC)
  have anaCoord (i : Fin 8) : AnalyticOnNhd ℂ (fun z => G z i) (ball (0:ℂ) R) :=
    fun z hz => analyticAt_pi_iff.mp (Ganalytic z hz) i
  have uNZ (z : ℂ) (hz : z∈ball (0:ℂ) R) : u z≠0 := by
    have t := (coord 1 z hz).mul (coord 3 z hz)
    have cst : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (nhds (u z*G z 3)) := t.congr (fun n => by
      change U (s n) z*(U (s n) z)⁻¹=1
      exact mul_inv_cancel₀ ((factors (s n)).UNotZero z hz))
    have eq : u z*G z 3=1 := tendsto_nhds_unique cst tendsto_const_nhds
    exact left_ne_zero_of_mul (eq ▸ one_ne_zero)
  have vNZ (z : ℂ) (hz : z∈ball (0:ℂ) R) : v z≠0 := by
    have t := (coord 2 z hz).mul (coord 4 z hz)
    have cst : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (nhds (v z*G z 4)) := t.congr (fun n => by
      change V (s n) z*(V (s n) z)⁻¹=1
      exact mul_inv_cancel₀ ((factors (s n)).VNotZero z hz))
    have eq : v z*G z 4=1 := tendsto_nhds_unique cst tendsto_const_nhds
    exact left_ne_zero_of_mul (eq ▸ one_ne_zero)
  refine ⟨s,g,u,v,a₀,b₀,c₀,sMono,aan,bbn,ccn,normA,normB,normC,anaCoord 0,
    anaCoord 1,anaCoord 2,uNZ,vNZ,?_,?_⟩
  · intro z hz
    have t := ((tendsto_const_nhds (x:=z)).sub aan).mul (coord 1 z hz)
    exact tendsto_nhds_unique (coord 0 z hz) (t.congr (fun n => ((factors (s n)).atZero z hz).symm))
  · intro z hz
    have t := (((tendsto_const_nhds (x:=z)).sub bbn).mul ((tendsto_const_nhds (x:=z)).sub ccn)).mul (coord 2 z hz)
    exact tendsto_nhds_unique ((coord 0 z hz).sub (tendsto_const_nhds (x:=(1:ℂ))))
      (t.congr (fun n => ((factors (s n)).atOne z hz).symm))

end
end KiwiLean.R400.FixedCountFactorLimit
