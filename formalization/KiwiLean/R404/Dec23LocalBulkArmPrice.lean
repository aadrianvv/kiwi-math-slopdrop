import KiwiLean.R404.Dec23ShellScaleInventory
import KiwiLean.R404.Dec23CompressedRunCost
import KiwiLean.R404.Dec23DefectDyadicPrice
/-! Genuine arm events and one-sided pivots on the original biased
percolation lattice: for *any* number k of white global arms (and two
black), a uniform four/six exponent gap on the strictly local shells is
enough to price this bulk site at the exact four-arm exponent. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Pivotal ArmScaleCost
open scoped Classical ENNReal BigOperators

def runBoard (x:Site)(R:ℕ→ℕ)(i t:ℕ):Set Site :=
  boxAround x (R t-1)∩(boxAround x (R i-1))ᶜ

theorem nested_run_board (x:Site){R:ℕ→ℕ}(up:Monotone R): NestedRunBoard (runBoard x R):=by
  constructor
  · intro i t;exact (finite_boxAround x (R t-1)).subset inter_subset_left
  · intro i j k l ij kl z hz
    refine ⟨(show latticeDist x z≤R k-1 from hz.1).trans (Nat.sub_le_sub_right (up kl) 1),?_⟩
    intro low
    exact hz.2 ((show latticeDist x z≤R i-1 from low).trans (Nat.sub_le_sub_right (up ij) 1))
  · intro i j t _ _
    apply disjoint_left.mpr
    intro z h g
    exact g.2 ((show latticeDist x z≤R j-1 from h.1).trans (Nat.sub_le_sub_right (up (Nat.le_succ j)) 1))

def phaseRun (k:ℕ)(x:Site)(R:ℕ→ℕ)(i t:ℕ):Set Config :=
  if i=t then Set.univ else phaseEvent k x (R i) (R t-1)

theorem phase_reads_grid (k:ℕ)(x:Site)(R:ℕ→ℕ):RunReads (runBoard x R) (phaseRun k x R):=by
  intro i t _
  by_cases eq:i=t
  · rw [phaseRun,ite_eq_left eq]
    exact fun _ _ _=>Iff.rfl
  · rw [phaseRun,ite_eq_right eq]
    exact shell_reads k x (R i) (R t-1)

theorem compressed_actual_flag {c:Site}{r T k N m:ℕ}(v:Board c T)(R:ℕ→ℕ)
    (budget:k≤m+1)(up:StrictMono R)(r0:3≤R 0)
    (room:boxAround v.val (R N)⊆boxAround c T∩(boxAround c (r-1))ᶜ)
    (apart:Disjoint (boxAround v.val (R N)) (boxAround c r∪{y|latticeDist c y=T})):
    shellTimeFlag k c r T v.val ⊆ compressed (phaseRun 2 v.val R) (phaseRun 4 v.val R) m 0 N:=by
  intro w flag
  obtain ⟨B,remain⟩:=mem_iUnion.mp (positive_pivot_scale_inventory v R up r0 room apart flag)
  obtain ⟨hB,evidence⟩:=mem_iUnion.mp remain
  obtain ⟨sub,card⟩:=Finset.mem_filter.mp hB
  have within:B⊆Finset.Ico 0 N:=by simpa only [Nat.Ico_zero_eq_range] using Finset.mem_powerset.mp sub
  have part (a b:ℕ)(ab:a<b)(bt:b≤N)(cl:Disjoint (Finset.Ico a b) B):
      w∈phaseEvent (if (∃ h ∈ B, h < a) then 4 else 2) v.val (R a) (R b-1):=by
    have same:Finset.Icc a (b-1)=Finset.Ico a b:=by
      ext z;simp only [Finset.mem_Icc,Finset.mem_Ico];omega
    have h:=evidence a (b-1) (by omega) (by omega) (same ▸ cl)
    have valid:b-1+1=b:=by omega
    simpa only [phaseEvent,mem_ofPred_eq,valid] using h
  apply compressed_of_evidence _ _ m (Nat.zero_le _) within (by omega)
  · intro a b _ ab bt cl none
    by_cases eq:a=b
    · simp [phaseRun,eq]
    · rw [phaseRun,ite_eq_right eq]
      simpa only [ite_eq_right none] using part a b (lt_of_le_of_ne ab eq) bt cl
  · intro a b _ ab bt cl some
    by_cases eq:a=b
    · simp [phaseRun,eq]
    · rw [phaseRun,ite_eq_right eq]
      simpa only [ite_eq_left some] using part a b (lt_of_le_of_ne ab eq) bt cl

theorem local_bulk_annular_pivot_price {c:Site}{r T k N m:ℕ}(v:Board c T)(R:ℕ→ℕ)
    (budget:k≤m+2)(up:StrictMono R)(r0:3≤R 0)
    (room:boxAround v.val (R N)⊆boxAround c T∩(boxAround c (r-1))ᶜ)
    (apart:Disjoint (boxAround v.val (R N)) (boxAround c r∪{y|latticeDist c y=T}))
    (p:Icc (0:ℝ) 1){K A b θ ρ:ℝ}(K0:0≤K)(A0:0≤A)(b0:0≤b)(bθ:b<θ)(θρ:θ<ρ)
    (four:RunPower p N (phaseRun 2 v.val R) K ρ)(six:RunPower p N (phaseRun 4 v.val R) A b):
    (siteLaw p).real (shellTimeFlag k c r T v.val)≤(K+K*suffixBudget A (θ-b) m/(ρ-θ))*ρ^N:=by
  have included:=compressed_actual_flag (m:=m+1) v R budget up r0 room apart
  have bound:=mixed_run_power (nested_run_board v.val up.monotone) p N _ _
      (phase_reads_grid 2 v.val R) (phase_reads_grid 4 v.val R) K0 A0 b0 bθ θρ four six m 0 N (Nat.zero_le _) le_rfl
  exact (measureReal_mono included (measure_ne_top _ _)).trans (by simpa only [Nat.sub_zero] using bound)

#print axioms compressed_actual_flag
#print axioms local_bulk_annular_pivot_price
end KiwiLean.R404.Triangular.ArmMenger