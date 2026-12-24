import KiwiLean.R404.Dec23CriticalAnchoredPowers
/-! Honest critical paper interface, before the dynamic proof. With the
ordinary, unmarked, unordered polychromatic P_j of Du–Gao–Li–Zhuang,
Theorem 1.2 (1.6) gives the fixed-root normalized limit, and Lemma 2.6(3)
and Remark 2.7 give the logarithmic exponent along arbitrary moving radii.
The exponent conversion and uniformization below are proved, not additional
paper hypotheses. Admissible inner radii may start arbitrarily late. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Filter Real MeasureTheory PhysicalArm KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def polyExponent (j:ℕ):ℝ:=((j:ℝ)^2-1)/12

structure CriticalPaperLimits (D:ℝ→Set Site):Prop where
  fixed:∃S:ℝ,∀u:ℝ,S≤u→∃a:ℝ,Tendsto (fun v:ℝ=>weight D critical 4 u v * v^(5/4:ℝ)) atTop (𝓝 a)
  ratio:∀j:ℕ,j=4 ∨ j=6 → ∃S:ℝ,∀u v:ℕ→ℝ,(∀n,S≤u n)→(∀n,0<u n ∧ u n<v n)→
    Tendsto (fun n=>u n/v n) atTop (𝓝 0)→
    Tendsto (fun n=>Real.log (weight D critical j (u n) (v n))/Real.log (u n/v n)) atTop (𝓝 (polyExponent j))

theorem uniform_power_of_sequential_log (P:ℝ→ℝ→ℝ){S α e:ℝ}(gap:e<α)
    (raw:∀u v:ℕ→ℝ,(∀n,S≤u n)→(∀n,0<u n ∧ u n<v n)→Tendsto (fun n=>u n/v n) atTop (𝓝 0)→
       Tendsto (fun n=>Real.log (P (u n) (v n))/Real.log (u n/v n)) atTop (𝓝 α)):
    ∃d:ℝ,0<d ∧ ∀u v:ℝ,max 1 S≤u→u<v→u/v≤d→P u v≤(u/v)^e:=by
  by_contra! no
  have bad(n:ℕ):∃u v:ℝ,max 1 S≤u ∧ u<v ∧ u/v≤1/((n:ℝ)+1) ∧ (u/v)^e<P u v:=by
    obtain ⟨u,v,big,wide,low,h⟩:=no (1/((n:ℝ)+1)) (by positivity)
    exact ⟨u,v,big,wide,low,h⟩
  choose u v su uv low fail using bad
  have pos(n:ℕ):0<u n:=zero_lt_one.trans_le ((le_max_left _ _).trans (su n))
  have small:Tendsto (fun n=>u n/v n) atTop (𝓝 0):=
    squeeze_zero (fun n=>div_nonneg (pos n).le ((pos n).trans (uv n)).le) low tendsto_one_div_add_atTop_nhds_zero_nat
  have good:=raw u v (fun n=>(le_max_right _ _).trans (su n)) (fun n=>⟨pos n,uv n⟩) small
  obtain ⟨n,ln⟩:=(good.eventually (eventually_gt_nhds gap)).exists
  have xp:=div_pos (pos n) ((pos n).trans (uv n))
  have under:u n/v n<1:=(div_lt_one ((pos n).trans (uv n))).mpr (uv n)
  have rev:= (lt_div_iff_of_neg (Real.log_neg xp under)).mp ln
  have loggy:=Real.log_lt_log (Real.rpow_pos_of_pos xp e) (fail n)
  rw [Real.log_rpow xp e] at loggy
  exact rev.not_gt loggy

theorem critical_orders_from_literature {D:ℝ→Set Site}(raw:CriticalPaperLimits D):CriticalDiskOrders D:=by
  obtain ⟨S,fix⟩:=raw.fixed
  refine ⟨⟨S,?_⟩,?_⟩
  · intro u su
    obtain ⟨c,h⟩:=fix u su
    exact ⟨c+1,(h.eventually (eventually_lt_nhds (lt_add_one c))).mono (fun _ z=>z.le)⟩
  · intro j jj
    obtain ⟨S,h⟩:=raw.ratio j jj
    have gap:(if j=4 then (1:ℝ) else 5/2)<polyExponent j:=by rcases jj with rfl|rfl <;> norm_num [polyExponent]
    obtain ⟨d,dp,res⟩:=uniform_power_of_sequential_log (fun u v=>weight D critical j u v) gap h
    exact ⟨max 1 S,d,dp,res⟩

#print axioms uniform_power_of_sequential_log
#print axioms critical_orders_from_literature
end KiwiLean.R404.Triangular.ArmMenger