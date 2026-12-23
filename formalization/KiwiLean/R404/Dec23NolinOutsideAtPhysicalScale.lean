import KiwiLean.R404.Dec23NolinFourStripGrowth
import KiwiLean.R404.Dec23NolinUpperLength
import KiwiLean.R404.Dec23OutsideFromRawRectangles
/-! Remove the independent pair of outside-decay premises at the
postulated power-law scale. The sole rectangle-decay statement below
is the original supercritical 4-by-1 estimate at the actual L(p),
van den Berg--Nolin (2.4); the scale change and reflected channel
are deductions, as are all additional aspect ratios. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Clock Pivotal

def FourByOneAtLength (L:Icc (0:ℝ) 1→ℕ):Prop :=
  ∃B c:ℝ,0≤B ∧ 0<c ∧ ∀p:Icc (0:ℝ) 1, (1/2:ℝ)<(p:ℝ) →
    0<L p ∧ ∀n:ℕ,0<n → (siteLaw p).real (horizontalRect 0 0 (4*n) n)ᶜ ≤
      B*Real.exp (-(c*((n:ℝ)/(L p:ℝ))))

theorem outside_decay_from_four_by_one {T:ℝ→Set Site} {C d:ℝ} (disk:DiskInput T C d)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ A:ℝ} (product:ProductUpper L u₀ A)
    (raw:FourByOneAtLength L):OffCriticalCrossingDecay := by
  obtain ⟨K,Kp,upper⟩:=upper_characteristic_length disk product
  obtain ⟨B,c,B0,cp,base⟩:=raw
  refine ⟨9*B,c/K,mul_nonneg (by norm_num) B0,div_pos cp Kp,?_⟩
  have super (q:Icc (0:ℝ) 1)(above:(1/2:ℝ)<(q:ℝ))(n:ℕ)(np:0<n):
      9*(siteLaw q).real (horizontalRect 0 0 (4*n) n)ᶜ ≤
        (9*B)*Real.exp (-((c/K)*((n:ℝ)/referenceRadius q))) := by
    obtain ⟨plen,block⟩:=base q above
    have length:0<(L q:ℝ):=by exact_mod_cast plen
    have neq:q ≠ critical:=by intro he;subst q;exact (lt_irrefl (1/2:ℝ)) above
    have ref:0<referenceRadius q:=by
      change 0 < |(q:ℝ)-1/2|^(-(4/3:ℝ))
      exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr above.ne')) _
    have hL:(L q:ℝ) ≤ K*referenceRadius q:=upper q neq
    have shrink:(n:ℝ)/(K*referenceRadius q) ≤ (n:ℝ)/(L q:ℝ):=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) length hL
    have fix:c*((n:ℝ)/(K*referenceRadius q))=(c/K)*((n:ℝ)/referenceRadius q):=by ring
    have exp_le:=Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left shrink cp.le))
    rw [fix] at exp_le
    exact (mul_le_mul_of_nonneg_left (block n np) (by norm_num : (0:ℝ)≤9)).trans
      (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left exp_le (mul_nonneg (by norm_num) B0))
  intro p pc
  rcases lt_or_gt_of_ne pc with under|above
  · left
    intro n np
    let q:=unitInterval.symm p
    have above:(1/2:ℝ)<(q:ℝ):=by change 1/2 < 1-(p:ℝ);linarith
    have same:referenceRadius q=referenceRadius p:=by
      unfold referenceRadius
      change |1-(p:ℝ)-1/2|^_ = _
      rw [show (1:ℝ)-p-1/2= -((p:ℝ)-1/2) by ring,abs_neg]
    have h:=(minority_strip_failure q np).2
    rw [show unitInterval.symm q=p from dual_dual p] at h
    exact h.trans (same ▸ super q above n np)
  right
  exact fun n np=>(minority_strip_failure p np).1.trans (super p above n np)

#print axioms outside_decay_from_four_by_one
end KiwiLean.R404.Triangular.Nolin