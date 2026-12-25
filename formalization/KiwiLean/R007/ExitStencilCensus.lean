import KiwiLean.R007.ExactScaledExitCell
import KiwiLean.R007.CompactExitHeatMesh
/-! Exact reconstruction of the changing macroscopic dyadic/terminal
stencil by its physical cells. Use ceil(Nx)-1, which makes the formula
valid even at grid endpoints with our left-open right-closed convention. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

def exitAddress (N:ℕ)(v:ℝ):ℕ:=⌈v*N⌉₊-1
def exitRetainedIndices (N:ℕ)(ε:ℝ):Finset ℕ:=Finset.Ico ⌈ε*N⌉₊ N
def integerExitSeed (N:ℕ)(ε:ℝ)(w:ℕ→ℝ)(x:ℝ):ℝ:=
  ∑i∈exitRetainedIndices N ε,w i*exitCellRaw N i x

theorem exit_address_bounds {N:ℕ}(np:0<N){x:ℝ}(xp:0<x):
    (exitAddress N x:ℝ)<x*N ∧ x*N≤(exitAddress N x:ℝ)+1:=by
  have n0:0<(N:ℝ):=by exact_mod_cast np
  have p:0<⌈x*N⌉₊:=Nat.ceil_pos.mpr (mul_pos xp n0)
  have succ:exitAddress N x+1=⌈x*N⌉₊:=Nat.sub_add_cancel p
  have eq:(exitAddress N x:ℝ)+1=(⌈x*N⌉₊:ℝ):=by exact_mod_cast succ
  exact ⟨by linarith only [eq,Nat.ceil_lt_add_one (mul_nonneg xp.le n0.le)],eq.ge.trans' (Nat.le_ceil _)⟩

theorem exit_address_cell {N:ℕ}(np:0<N){x:ℝ}(xp:0<x)(i:ℕ):
    x∈exitCellI N i↔i=exitAddress N x:=by
  have n0:0<(N:ℝ):=by exact_mod_cast np
  obtain ⟨a,b⟩:=exit_address_bounds np xp
  change (i/N<x ∧ x≤((i:ℝ)+1)/N)↔_
  rw [div_lt_iff₀ n0,le_div_iff₀ n0]
  constructor
  · intro ⟨c,d⟩
    rcases lt_trichotomy i (exitAddress N x) with L|E|H
    · have h:(i:ℝ)+1≤exitAddress N x:=by exact_mod_cast L
      exact False.elim (not_lt_of_ge (d.trans h) a)
    · exact E
    · have h:(exitAddress N x:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast H
      exact False.elim (not_lt_of_ge (b.trans h) c)
  · rintro rfl;exact ⟨a,b⟩

theorem integer_exit_read_at {N:ℕ}(np:0<N)(ε:ℝ){x:ℝ}(xp:0<x)(w:ℕ→ℝ):
    integerExitSeed N ε w x=
      if exitAddress N x ∈ exitRetainedIndices N ε then w (exitAddress N x) else 0:=by
  classical
  unfold integerExitSeed
  by_cases h:exitAddress N x∈exitRetainedIndices N ε
  · rw [ite_eq_left h,sum_eq_single_of_mem (exitAddress N x) h]
    · rw [exitCellRaw,indicator_of_mem ((exit_address_cell np xp _).mpr rfl),mul_one]
    · intro j _hj ne;rw [exitCellRaw,indicator_of_notMem (fun g=>ne ((exit_address_cell np xp j).mp g)),mul_zero]
  · rw [ite_eq_right h];apply sum_eq_zero
    intro j hj
    rw [exitCellRaw,indicator_of_notMem (fun p=>h (((exit_address_cell np xp _).mp p) ▸ hj)),mul_zero]

theorem address_eventually_retained {ε x:ℝ}(xp:0<x)(lo:ε<x)(upper:x≤1){N:ℕ→ℕ}(nl:Tendsto N atTop atTop):
    ∀ᶠ n in atTop,exitAddress (N n) x∈exitRetainedIndices (N n) ε:=by
  have Nreal:Tendsto (fun n=>(N n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp nl
  filter_upwards [nl.eventually_ge_atTop 1,Nreal.eventually_ge_atTop (1/(x-ε))] with n pos big
  obtain ⟨a,b⟩:=exit_address_bounds pos xp
  have gap:1≤(N n:ℝ)*(x-ε):=(div_le_iff₀ (sub_pos.mpr lo)).mp big
  change _∈Finset.Ico _ _
  apply Finset.mem_Ico.mpr
  constructor
  · apply Nat.ceil_le.mpr
    linarith only [gap,b]
  · have U:=mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg (α:=ℝ) (N n))
    rw [one_mul] at U
    exact_mod_cast a.trans_le U

theorem exit_address_limit {x:ℝ}(xp:0<x){N:ℕ→ℕ}(nl:Tendsto N atTop atTop):
    Tendsto (fun n=>(exitAddress (N n) x:ℝ)/N n) atTop (𝓝 x):=by
  have z:Tendsto (fun n=>1/(N n:ℝ)) atTop (𝓝 0):=
    tendsto_one_div_atTop_nhds_zero_nat.comp nl
  have big:=nl.eventually_ge_atTop 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun n=>x-1/(N n:ℝ)) atTop (𝓝 x) by simpa using tendsto_const_nhds.sub z) tendsto_const_nhds
  · filter_upwards [big] with n pn
    obtain ⟨_,u⟩:=exit_address_bounds pn xp
    have pos:0<(N n:ℝ):=by exact_mod_cast pn
    apply (le_div_iff₀ pos).mpr
    rw [sub_mul,one_div_mul_cancel pos.ne'];linarith only [u]
  · filter_upwards [big] with n pn
    obtain ⟨l,_⟩:=exit_address_bounds pn xp
    exact ((div_lt_iff₀ (show 0<(N n:ℝ) by exact_mod_cast pn)).mpr l).le

#print axioms integer_exit_read_at
#print axioms address_eventually_retained
#print axioms exit_address_limit
end KiwiLean.R007.Gaussian
