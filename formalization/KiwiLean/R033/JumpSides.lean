import KiwiLean.R033.DiscretePulse
/-! The two genuine cumulative conventions for the entire signed atomic
measure. The right-hand limit at a site adds *all* its atoms, even if an
original coefficient has an atom in its distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped Topology
def jumpRead (closed:Bool)(c w y:ℝ):ℝ:=if closed then (if c≤y then w else 0) else atomStep c w y
theorem one_jump_right (c w y:ℝ):Tendsto (atomStep c w) (𝓝[>] y) (𝓝 (jumpRead true c w y)):=by
  by_cases h:c≤y
  · have E:atomStep c w =ᶠ[𝓝[>] y] fun _=>w:=by
      filter_upwards [self_mem_nhdsWithin] with z hz using ite_eq_left (h.trans_lt hz)
    simpa only [jumpRead,ite_true,ite_eq_left h] using ((tendsto_congr' E).mpr tendsto_const_nhds)
  · have E:atomStep c w =ᶠ[𝓝[>] y] fun _=>0:=by
      have U:Iio c ∈ 𝓝[>] y:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))
      filter_upwards [U] with z hz using ite_eq_right (not_lt_of_ge (le_of_lt hz))
    simpa only [jumpRead,ite_true,ite_eq_right h] using ((tendsto_congr' E).mpr tendsto_const_nhds)

theorem both_jump_bounds {ι:Type*}[Fintype ι] (x u:ι→ℝ) (W:ℝ→ℝ) (hw:Continuous W)
    {a b M:ℝ}(endpts:∀i,x i<b)
    (bound:∀y∈Icc a b,|(∑i,atomStep (x i) (u i) y)-W y|≤M):
    ∀closed:Bool,∀y∈Icc a b,|(∑i,jumpRead closed (x i) (u i) y)-W y|≤M:=by
  intro closed y hy
  cases closed with
  | false=>exact bound y hy
  | true=>
    rcases lt_or_eq_of_le hy.2 with yb|yb
    · have h:Tendsto (fun z=>∑i,atomStep (x i) (u i) z) (𝓝[>] y)
          (𝓝 (∑i,jumpRead true (x i) (u i) y)):=tendsto_finsetSum _ (fun i _=>one_jump_right (x i) (u i) y)
      apply le_of_tendsto ((h.sub (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).abs)
      have V:Iio b∈𝓝[>] y:=mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds yb)
      filter_upwards [self_mem_nhdsWithin,V] with z hz hz' using bound z ⟨hy.1.trans (le_of_lt hz),le_of_lt hz'⟩
    · subst y
      have E(i:ι):jumpRead true (x i) (u i) b=atomStep (x i) (u i) b:=by
        simp only [jumpRead,ite_true,ite_eq_left (endpts i).le,atomStep,ite_eq_left (endpts i)]
      simp_rw [E];exact bound b hy

#print axioms both_jump_bounds
end KiwiLean.R033
