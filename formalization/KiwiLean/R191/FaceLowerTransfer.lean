import KiwiLean.R191.VarianceConjunction
import KiwiLean.R191.GateVariance
import KiwiLean.R191.FiniteCapCover

/-!
# R191: from a single-cap stacking construction to the face lower bounds

Compactness provides a finite cover at exactly twice the target mass.
We apply one local construction to each of its members. A single set of
tests can be used for every face index, since all the local gaps hold
simultaneously. The resulting constant does not depend on the cover.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KiwiLean.R191

/-- Only the deterministic local construction is a hypothesis; there are
no further covering, scale, counting or probabilistic inputs. -/
theorem fixedFaceLower_of_pack {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hb : 0 < β)
    (hpack : ∀ {K C : Set (Ambient d)}, IsCompact K → Convex ℝ K → volume K = 1 →
      ∀ {m : ℕ}, C ∈ smallCaps volume K (ENNReal.ofReal (2/((m:ℝ)+1))) →
        volume.real C = 2/((m:ℝ)+1) → 2/((m:ℝ)+1) < (1/2:ℝ)^d →
        ∃ P : GatePack (volume.restrict K) C d (β/((m:ℝ)+1)),
          ∀ i : ℕ, i < d → P.Gap (hullFaceCount i) m) :
    FixedFaceLower d := by
  obtain ⟨c,hc,hgate⟩ := variance_lower_of_gate_tests hd hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgate
  obtain ⟨M,hM⟩ := exists_nat_gt (2 / (1/2:ℝ)^d)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (N+M+1)] with n hn
  obtain _|m := n
  · omega
  intro K hK hcv hvol
  have hp : 0 < (m:ℝ)+1 := by positivity
  have ht : 2/((m:ℝ)+1) < (1/2:ℝ)^d := by
    have hm : (M:ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp (by linarith : 2/(1/2:ℝ)^d < m+1)
  have ht' : 2/((m:ℝ)+1) < 1 :=
    ht.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨l,C,hC,hmass,hcov⟩ := exists_finite_cap_cover hK hvol
    (show 0 ≤ 1/((m:ℝ)+1) by positivity) (div_lt_div_of_pos_right (by norm_num) hp) ht'
  choose P hP using fun j : Fin l => hpack hK hcv hvol (hC j) (hmass j) ht
  intro i hi
  rw [Nat.cast_succ]
  exact hN m (by omega) hK hcv hvol hC hcov (regular_hullFaceCount i (m+1)) P
    (fun j => hP j i hi)

end KiwiLean.R191
