import KiwiLean.R404.Dec23CompressedRunCost
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Pivotal ArmScaleCost
open scoped ENNReal Classical BigOperators

/-! Only the four-arm interval *starting at i* is ever tested. All
later surviving runs use the stronger six-arm decay. This distinction
avoids any variable-inner sharp critical four-arm premise. -/
theorem single_prefix_run_power {U:ℕ→ℕ→Set Site}(shell:NestedRunBoard U)(p:Icc (0:ℝ) 1)(N:ℕ)
    (E F:ℕ→ℕ→Set Config)(e:RunReads U E)(f:RunReads U F){K A b θ r:ℝ}
    (K0:0≤K)(A0:0≤A)(b0:0≤b)(bθ:b<θ)(θr:θ<r)
    (i:ℕ)(four:∀j,i≤j→j≤N→(siteLaw p).real (E i j)≤K*r^(j-i))
    (six:RunPower p N F A b)(m t:ℕ)(it:i≤t)(tN:t≤N):
    (siteLaw p).real (compressed E F (m+1) i t)≤(K+K*suffixBudget A (θ-b) m/(r-θ))*r^(t-i):=by
  let C:=suffixBudget A (θ-b) m
  have C0:0≤C:=suffixBudget_nonneg A0 (sub_pos.mpr bθ) m
  have tail:=pure_run_power shell p N F f A0 b0 bθ six m
  have comp:=cost_sum_comparison (fun j=>(siteLaw p).real (E i j))
      (fun j=>(siteLaw p).real (compressed F F m (j+1) t)) (A:=K) (B:=C) (r:=r) (b:=θ)
      K0 ((b0.trans bθ.le).trans θr.le) i t (fun j hj=>four j (Finset.mem_Ico.mp hj).1 ((Finset.mem_Ico.mp hj).2.le.trans tN))
      (fun j hj=>tail (j+1) t (by have z: j<t := (Finset.mem_Ico.mp hj).2;omega) tN)
      (fun _ _=>measureReal_nonneg)
  have cap:=comp.trans (mul_le_mul_of_nonneg_left (prefix_gap (b0.trans bθ.le) θr i t) (mul_nonneg K0 C0))
  exact (compressed_price_step shell p m E F e f i t).trans
    ((add_le_add (four t it tN) cap).trans_eq (by change _=(K+K*C/(r-θ))*r^(t-i);ring))


#print axioms single_prefix_run_power
end KiwiLean.R404.Triangular.ArmMenger