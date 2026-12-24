import KiwiLean.R033.IIDSmallEnd
import KiwiLean.R033.PairSeparation
/-! An actual inverse-square-root bound (rather than an uninstantiated
good-sites estimate) for every nonconstant iid real coefficient law.
No moment, continuity, symmetry, or atom exclusion is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open ProbabilityTheory MeasureTheory Filter Set Real
open scoped ENNReal
theorem iid_small_end_inverse_sqrt (ν:Measure ℝ) [IsProbabilityMeasure ν]
    (nc:∀c:ℝ,¬((fun x:ℝ=>x) =ᵐ[ν] fun _=>c)):
    ∃a C:ℝ,0<a ∧ 0<C ∧ ∀(N:ℕ),0<N→∀(B:ℝ→ℝ),Continuous B→∀(I:Set ℝ),IsCompact I→
    ∀{d δ:ℝ},0≤d→d≤1→(∀x∈I,d≤|x|)→0≤δ→2*δ<a*d^(2*N)→
    (Measure.pi (fun _:Fin N=>ν)).real (nearCoefficients N B I δ) ≤ C/√(N:ℝ):=by
  obtain ⟨a,ha,pp⟩:=iid_pair_separation ν nc
  let p:ℝ:=(ν.prod ν).real (markedPairs a)
  have hp:0<p:=pp
  have sp:0<√p:=sqrt_pos.mpr hp
  refine ⟨a,2/√p+4/p,ha,add_pos (by positivity) (by positivity),?_⟩
  intro N hN B hB I hI d δ hd d1 sep ep gap
  have hpN:0<(N:ℝ):=by exact_mod_cast hN
  have sn:0<√(N:ℝ):=sqrt_pos.mpr hpN
  let m:=⌊(N:ℝ)*p/4⌋₊
  have f:(m:ℝ)≤(N:ℝ)*p/4:=Nat.floor_le (by positivity)
  have g:(N:ℝ)*p/4<(m:ℝ)+1:=Nat.lt_floor_add_one _
  have s1:√(N:ℝ)*√p/2≤√((m:ℝ)+1):=by
    calc
      _ = √((N:ℝ)*p/4) :=by rw [sqrt_div (mul_nonneg hpN.le hp.le),sqrt_mul hpN.le];norm_num
      _ ≤ _ :=sqrt_le_sqrt g.le
  have sq1:1≤√(N:ℝ):=by
    have m1:(1:ℝ)≤N:=by exact_mod_cast (show 1≤N by omega)
    simpa only [Real.sqrt_one] using sqrt_le_sqrt m1
  have sN:√(N:ℝ)≤(N:ℝ):=by nlinarith only [sq_sqrt hpN.le,mul_nonneg sn.le (sub_nonneg.mpr sq1)]
  have l:1/√((m:ℝ)+1)≤(2/√p)/√(N:ℝ):=by
    apply (one_div_le_one_div_of_le (by positivity) s1).trans_eq
    field_simp
  have r:4/((N:ℝ)*p)≤(4/p)/√(N:ℝ):=by
    apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) (mul_pos sn hp) (mul_le_mul_of_nonneg_right sN hp.le)).trans_eq
    ring
  exact (iid_small_end_bound ν N m hN B hB I hI ha.le hd d1 sep ep gap p rfl hp (by linarith only [f])).trans
    ((add_le_add l r).trans_eq (add_div _ _ _).symm)
#print axioms iid_small_end_inverse_sqrt
end KiwiLean.R033
