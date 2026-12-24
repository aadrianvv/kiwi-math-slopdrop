import KiwiLean.R404.Dec23CompressedSchedules
import KiwiLean.R404.Dec23ArmPriceReads
import KiwiLean.R404.Dec23RunKernel
/-! Unconditioned product estimate for real, finite, disjoint Bernoulli
site blocks, with an explicit horizon and an explicit allowance for each
number of cut sites. There is no sum over the positions of those sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Pivotal ArmScaleCost
open scoped Classical ENNReal BigOperators

structure NestedRunBoard (U:ℕ→ℕ→Set Site) : Prop where
  finite : ∀ i t, (U i t).Finite
  inside : ∀ i j k l, i≤j → k≤l → U j k ⊆ U i l
  disjoint : ∀ i j t, i≤j → j<t → Disjoint (U i j) (U (j+1) t)

def RunReads (U:ℕ→ℕ→Set Site)(E:ℕ→ℕ→Set Config) : Prop :=
  ∀i t,i≤t→ReadsSites (U i t) (E i t)

theorem compressed_reads {U:ℕ→ℕ→Set Site}(shell:NestedRunBoard U)(m:ℕ)
    (E F:ℕ→ℕ→Set Config)(e:RunReads U E)(f:RunReads U F):
    RunReads U (compressed E F m):=by
  induction m generalizing E F with
  | zero=>exact e
  | succ m ih=>
    intro i t it w v agree
    simp only [compressed,mem_union,mem_iUnion,mem_inter_iff]
    refine or_congr (e i t it w v agree) (exists_congr fun j=>exists_congr fun hj=>?_ )
    obtain ⟨ij,jt⟩:=Finset.mem_Ico.mp hj
    have read₁:=e i j ij w v (fun x hx=>agree x (shell.inside i i j t le_rfl jt.le hx))
    have read₂:=ih F F f f (j+1) t (by omega) w v
      (fun x hx=>agree x (shell.inside i (j+1) t t (by omega) le_rfl hx))
    exact and_congr read₁ read₂

theorem compressed_price_step {U:ℕ→ℕ→Set Site}(shell:NestedRunBoard U)
    (p:Icc (0:ℝ) 1)(m:ℕ)(E F:ℕ→ℕ→Set Config)(e:RunReads U E)(f:RunReads U F)
    (i t:ℕ):
    (siteLaw p).real (compressed E F (m+1) i t) ≤ (siteLaw p).real (E i t) +
     ∑j∈Finset.Ico i t,(siteLaw p).real (E i j)*(siteLaw p).real (compressed F F m (j+1) t):=by
  let μ:=siteLaw p
  let piece(j:ℕ):=E i j∩compressed F F m (j+1) t
  apply (measureReal_union_le _ _).trans
  apply add_le_add_right _ _
  apply (measureReal_biUnion_finset_le (μ:=μ) (Finset.Ico i t) piece).trans_eq
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨ij,jt⟩:=Finset.mem_Ico.mp hj
  exact measureReal_inter_of_reads p (shell.finite i j) (shell.finite (j+1) t)
    (shell.disjoint i j t ij jt) (e i j ij) (compressed_reads shell m F F f f (j+1) t (by omega))

def RunPower (p:Icc (0:ℝ) 1)(N:ℕ)(E:ℕ→ℕ→Set Config)(A r:ℝ):Prop:=
  ∀i t,i≤t→t≤N→(siteLaw p).real (E i t)≤A*r^(t-i)

def suffixBudget (A gap:ℝ) : ℕ→ℝ
  | 0=>A
  | m+1=>A + A*suffixBudget A gap m/gap

theorem suffixBudget_nonneg {A gap:ℝ}(a0:0≤A)(hg:0<gap)(m:ℕ):0≤suffixBudget A gap m:=by
  induction m with
  | zero=>exact a0
  | succ m ih=>exact add_nonneg a0 (div_nonneg (mul_nonneg a0 ih) hg.le)

theorem pure_run_power {U:ℕ→ℕ→Set Site}(shell:NestedRunBoard U)(p:Icc (0:ℝ) 1)(N:ℕ)
    (F:ℕ→ℕ→Set Config)(f:RunReads U F){A b θ:ℝ}(A0:0≤A)(b0:0≤b)(gap:b<θ)
    (prior:RunPower p N F A b)(m:ℕ):
    RunPower p N (compressed F F m) (suffixBudget A (θ-b) m) θ:=by
  induction m with
  | zero=>
    intro i t it tN
    exact (prior i t it tN).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 gap.le _) A0)
  | succ m ih=>
    intro i t it tN
    let C:=suffixBudget A (θ-b) m
    have C0:0≤C:=suffixBudget_nonneg A0 (sub_pos.mpr gap) m
    have comp:=cost_sum_comparison (fun j=>(siteLaw p).real (F i j))
      (fun j=>(siteLaw p).real (compressed F F m (j+1) t)) (A:=A) (B:=C) (r:=b) (b:=θ)
      A0 b0 i t (fun j hj=>prior i j (Finset.mem_Ico.mp hj).1 ((Finset.mem_Ico.mp hj).2.le.trans tN))
      (fun j hj=>ih (j+1) t (by have z: j<t := (Finset.mem_Ico.mp hj).2;omega) tN)
      (fun _ _=>measureReal_nonneg)
    have cap:=comp.trans (mul_le_mul_of_nonneg_left (suffix_gap b0 gap i t) (mul_nonneg A0 C0))
    have first:=(prior i t it tN).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 gap.le _) A0)
    exact (compressed_price_step shell p m F F f f i t).trans
      ((add_le_add first cap).trans_eq (by change _=(A+A*C/(θ-b))*θ^(t-i);ring))

/-- The extra cut sites cost only a constant: the four-arm exponent is
unchanged even when differentiating the six-arm event itself. -/
theorem mixed_run_power {U:ℕ→ℕ→Set Site}(shell:NestedRunBoard U)(p:Icc (0:ℝ) 1)(N:ℕ)
    (E F:ℕ→ℕ→Set Config)(e:RunReads U E)(f:RunReads U F){K A b θ r:ℝ}
    (K0:0≤K)(A0:0≤A)(b0:0≤b)(bθ:b<θ)(θr:θ<r)
    (four:RunPower p N E K r)(six:RunPower p N F A b)(m:ℕ):
    RunPower p N (compressed E F (m+1)) (K+K*suffixBudget A (θ-b) m/(r-θ)) r:=by
  intro i t it tN
  let C:=suffixBudget A (θ-b) m
  have C0:0≤C:=suffixBudget_nonneg A0 (sub_pos.mpr bθ) m
  have tail:=pure_run_power shell p N F f A0 b0 bθ six m
  have comp:=cost_sum_comparison (fun j=>(siteLaw p).real (E i j))
      (fun j=>(siteLaw p).real (compressed F F m (j+1) t)) (A:=K) (B:=C) (r:=r) (b:=θ)
      K0 ((b0.trans bθ.le).trans θr.le) i t (fun j hj=>four i j (Finset.mem_Ico.mp hj).1 ((Finset.mem_Ico.mp hj).2.le.trans tN))
      (fun j hj=>tail (j+1) t (by have z: j<t := (Finset.mem_Ico.mp hj).2;omega) tN)
      (fun _ _=>measureReal_nonneg)
  have cap:=comp.trans (mul_le_mul_of_nonneg_left (prefix_gap (b0.trans bθ.le) θr i t) (mul_nonneg K0 C0))
  exact (compressed_price_step shell p m E F e f i t).trans
    ((add_le_add (four i t it tN) cap).trans_eq (by change _=(K+K*C/(r-θ))*r^(t-i);ring))

#print axioms compressed_reads
#print axioms compressed_price_step
#print axioms pure_run_power
#print axioms mixed_run_power
end KiwiLean.R404.Triangular.ArmMenger