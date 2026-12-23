import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! Identifying the macroscopic length unit from the negative nearcritical
ordinary state instead of silently identifying two microscopic four-arm
conventions. A nontrivial subcritical square-crossing curve cannot repeat
under any nonunit dilation; neither continuity in the radius nor strict
monotonicity is required. -/
noncomputable section
namespace KiwiLean.R404
open Real Set Filter Metric
open scoped Topology

theorem no_large_dilation_symmetry (f:ℝ→ℝ)(dec:Tendsto f atTop (𝓝 0)){r:ℝ}
    (rp:0<r)(non:f r≠0){a:ℝ}(large:1<a)(rep:∀u:ℝ,0<u→f (a*u)=f u):False:=by
  have ap:0<a:=zero_lt_one.trans large
  have same (n:ℕ):f (a^n*r)=f r:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ',mul_assoc,rep _ (mul_pos (pow_pos ap _) rp),ih]
  have seq:Tendsto (fun n:ℕ=>a^n*r) atTop atTop:=
    (tendsto_mul_const_atTop_of_pos rp).mpr (tendsto_pow_atTop_atTop_of_one_lt large)
  apply non
  have H:Tendsto (fun _:ℕ=>f r) atTop (𝓝 0):=(dec.comp seq).congr (fun n=>same n)
  exact tendsto_nhds_unique tendsto_const_nhds H

theorem two_phase_units_agree (f g:ℝ→ℝ)(dec:Tendsto f atTop (𝓝 0)){r:ℝ}
    (rp:0<r)(non:f r≠0){s t:ℝ}(sp:0<s)(tp:0<t)
    (one:∀u:ℝ,0<u→g u=f (s*u))(two:∀u:ℝ,0<u→g u=f (t*u)):s=t:=by
  have impossible {u v:ℝ}(up:0<u)(ne:u<v)(H:∀x:ℝ,0<x→f (u*x)=f (v*x)):False:=by
    apply no_large_dilation_symmetry f dec rp non ((one_lt_div up).mpr ne)
    intro x xp
    have eq:=H (x/u) (div_pos xp up)
    convert eq.symm using 1 <;> field_simp [up.ne'] <;> ring
  rcases lt_trichotomy s t with lt|eq|gt
  · exact (impossible sp lt (fun x xp=>(one x xp).symm.trans (two x xp))).elim
  · exact eq
  · exact (impossible tp gt (fun x xp=>(two x xp).symm.trans (one x xp))).elim

theorem scale_ratio_from_ordinary_state (f g:ℝ→ℝ)(dec:Tendsto f atTop (𝓝 0)){r:ℝ}
    (rp:0<r)(non:f r≠0)(R:ℕ→ℝ){l h:ℝ}(lp:0<l)(bounded:∀ᶠ n in atTop,R n∈Icc l h)
    (physical:∀u:ℕ→ℕ,Tendsto u atTop atTop→∀s∈Icc l h,Tendsto (R∘u) atTop (𝓝 s)→∀x:ℝ,0<x→g x=f (s*x)):
    ∃s∈Icc l h,Tendsto R atTop (𝓝 s):=by
  obtain ⟨s,sm,u,ug,sL⟩:=isCompact_Icc.tendsto_subseq' bounded.frequently
  refine ⟨s,sm,?_⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro v vg
  have bd:∀ᶠ n in atTop,R (v n)∈Icc l h:=vg.eventually bounded
  obtain ⟨t,tm,w,wg,tL⟩:=isCompact_Icc.tendsto_subseq' bd.frequently
  have eq:s=t:=two_phase_units_agree f g dec rp non (lp.trans_le sm.1) (lp.trans_le tm.1)
     (physical u ug.tendsto_atTop s sm sL) (physical (v∘w) (vg.comp wg.tendsto_atTop) t tm tL)
  exact ⟨w,eq.symm ▸ tL⟩

#print axioms two_phase_units_agree
#print axioms scale_ratio_from_ordinary_state
end KiwiLean.R404
end
