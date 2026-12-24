import KiwiLean.R404.GateAreaExtension
import KiwiLean.R404.Dec23SignedBoardCost

/-! Compare the signed Russo sum of the four-arm event with that of
a single square. Integrating against the square crossing probability
avoids any prior restriction on the distance from criticality. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm RectPivotal ArmMenger
open scoped Topology Classical

def CriticalLower : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ r : ℕ in atTop, a ≤ mass critical r * (r:ℝ)^(5/4:ℝ)

abbrev cost (p : Icc (0:ℝ) 1) (r : ℕ) :=
  physicalSignedMass (boxAround 0 (r+4*r+4*r)) (finite_boxAround 0 _) (cross r (4*r) (4*r)) p

abbrev squareCost (p : Icc (0:ℝ) 1) (n : ℕ) :=
  physicalSignedMass (axisRectangle 0 0 n n) (axisRectangle_finite 0 0 n n)
    (horizontalRect 0 0 n n) p

theorem squareCost_eq (p : Icc (0:ℝ) 1) (n : ℕ) :
    let : Fintype (axisRectangle 0 0 n n) := (axisRectangle_finite 0 0 n n).fintype
    squareCost p n = ∑ i : axisRectangle 0 0 n n, rectPivotalProbability p n n i.val := by
  let : Fintype (axisRectangle 0 0 n n) := (axisRectangle_finite 0 0 n n).fintype
  apply Finset.sum_congr rfl
  intro i _
  have none : siteCreates (horizontalRect 0 0 n n) i.val false = ∅ :=
    eq_empty_of_forall_notMem fun ω h => h.2 (rect_update_mono n n i.val ω h.1)
  rw [none,measureReal_empty,sub_zero]
  rfl

private theorem reads_gate (r : ℕ) :
    Pivotal.ReadsSites (boxAround 0 (r+4*r+4*r)) (cross r (4*r) (4*r)) :=
  fun _ _ h => cross_reads r (4*r) (4*r) (fun {_} hz => h _ hz)

/-- Reflection through the critical parameter swaps the two signed
contributions. In particular there is exact cancellation at criticality. -/
theorem critical_cost_zero (r : ℕ) : cost critical r = 0 := by
  let f := biasProfile (boxAround 0 (r+4*r+4*r)) (finite_boxAround 0 _) (cross r (4*r) (4*r))
  have D : HasDerivAt f (cost critical r) (1/2:ℝ) :=
    signed_board_russo _ (reads_gate r) critical
  have E : f =ᶠ[𝓝 (1/2:ℝ)] f ∘ (fun t => 1-t) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)] with t ht
    let p : Icc (0:ℝ) 1 := ⟨t,ht.1.le,ht.2.le⟩
    change f (p:ℝ) = f (unitInterval.symm p : ℝ)
    exact (biasProfile_value _ (reads_gate r) p).trans ((cross_exchange p r (4*r) (4*r)).trans
      (biasProfile_value _ (reads_gate r) (unitInterval.symm p)).symm)
  have D' : HasDerivAt f (cost critical r) (1 - 1/2:ℝ) := by norm_num; exact D
  have eq := D.unique ((D'.comp (1/2:ℝ) ((hasDerivAt_id' (1/2:ℝ)).const_sub 1)).congr_of_eventuallyEq E)
  linarith

/-- A one-sided comparison only on the subcritical side. The square
cost is the actual sum of pivotal probabilities in the 4r-square. -/
def SignedComparison (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, 0 < (p:ℝ) → (p:ℝ) < 1/2 →
    NoEarlier ε p (4*r+1) → cost p r ≤ C * squareCost p (4*r) * mass p r

theorem gate_of_signed {ε : ℝ} (core : CriticalLower) (cap : SignedComparison ε) :
    GateLower ε := by
  obtain ⟨a,ap,base⟩ := core
  obtain ⟨C,Cp,bound⟩ := cap
  refine ⟨a * Real.exp (-C),mul_pos ap (Real.exp_pos _),?_⟩
  filter_upwards [base,bound] with r price signed p pp pc guard
  let f := biasProfile (boxAround 0 (r+4*r+4*r)) (finite_boxAround 0 _) (cross r (4*r) (4*r))
  let g := biasProfile (axisRectangle 0 0 (4*r) (4*r)) (axisRectangle_finite 0 0 (4*r) (4*r))
    (horizontalRect 0 0 (4*r) (4*r))
  let G := fun t => f t * Real.exp (-C * g t)
  have gate (q : Icc (0:ℝ) 1) : f q = mass q r := biasProfile_value _ (reads_gate r) q
  have sq (q : Icc (0:ℝ) 1) : g q = (siteLaw q).real (horizontalRect 0 0 (4*r) (4*r)) :=
    biasProfile_value _ (rect_reads _ _) q
  have D (q : Icc (0:ℝ) 1) :
      HasDerivAt G ((cost q r - C*squareCost q (4*r)*mass q r) * Real.exp (-C*g q)) (q:ℝ) := by
    have d : HasDerivAt f (cost q r) (q:ℝ) := signed_board_russo _ (reads_gate r) q
    have e : HasDerivAt g (squareCost q (4*r)) (q:ℝ) := signed_board_russo _ (rect_reads _ _) q
    convert d.mul (e.const_mul (-C)).exp using 1
    rw [gate]; ring
  have pt {t : ℝ} (ht : t ∈ Icc (p:ℝ) (1/2:ℝ)) : t ∈ Icc (0:ℝ) 1 :=
    ⟨pp.le.trans ht.1,ht.2.trans (by norm_num)⟩
  have fall : AntitoneOn G (Icc (p:ℝ) (1/2:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun t ht => (D ⟨t,pt ht⟩).continuousAt.continuousWithinAt
    · exact fun t ht => (D ⟨t,pt (interior_subset ht)⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      let q : Icc (0:ℝ) 1 := ⟨t,pt ⟨ht.1.le,ht.2.le⟩⟩
      have near : |(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)| := by
        change |t-1/2| ≤ |(p:ℝ)-1/2|
        rw [abs_of_neg (sub_neg.mpr ht.2),abs_of_neg (sub_neg.mpr pc)]
        linarith [ht.1]
      change deriv G (q:ℝ) ≤ 0
      rw [(D q).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (signed q (pp.trans ht.1) ht.2 (guard.shrink near le_rfl))) (Real.exp_pos _).le
  have comp : G critical ≤ G p := fall (left_mem_Icc.mpr pc.le) (right_mem_Icc.mpr pc.le) pc.le
  unfold G at comp
  rw [gate,gate] at comp
  have low : Real.exp (-C) ≤ Real.exp (-C*g critical) := by
    have le : g critical ≤ 1 := (sq critical).le.trans measureReal_le_one
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hi : Real.exp (-C*g p) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) ((sq p).symm ▸ measureReal_nonneg))
  have mp : mass critical r * Real.exp (-C) ≤ mass p r :=
    (mul_le_mul_of_nonneg_left low measureReal_nonneg).trans
      (comp.trans (mul_le_of_le_one_right measureReal_nonneg hi))
  exact (mul_le_mul_of_nonneg_right price (Real.exp_pos _).le).trans (by
    rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right mp (by positivity))

/-- A sufficient criterion involving just one event. By the bulk
landing estimate its area times its probability is already bounded
by a constant times the derivative of the square crossing. -/
def QuadraticCost (ε : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, 0 < (p:ℝ) → (p:ℝ) < 1/2 →
    NoEarlier ε p (4*r+1) → cost p r ≤ K * (r:ℝ)^2 * (mass p r)^2

theorem signed_of_quadratic {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2)
    (cap : QuadraticCost ε) : SignedComparison ε := by
  obtain ⟨K,Kp,h⟩ := cap
  obtain ⟨b,bp,extend⟩ := landed_from_one_cross ep eh
  refine ⟨K/b,div_pos Kp bp,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with r pay rp p pp pc guard
  have minor : minority p = p := min_eq_left (show (p:ℝ) ≤ 1 - (p:ℝ) by linarith)
  have square : ε ≤ (siteLaw p).real (horizontalRect 0 0 (2*r) (2*r)) := by
    by_contra! h
    exact guard (2*r) (by omega) ⟨by omega,by rw [minor]; exact h.le⟩
  have price := extend p pc.le r r rp le_rfl (by omega) square
  have bulk : (r:ℝ)^2 * (mass p r * b) ≤ squareCost p (4*r) := by
    rw [squareCost_eq]
    exact centralBoard_sum_lower p
      (fun x hx => (price x hx).trans (landed_probability_le_pivotal p (by omega : 0 < 4*r) x))
  apply (pay p pp pc guard).trans
  calc
    _ = K/b * ((r:ℝ)^2 * (mass p r * b)) * mass p r := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left bulk (div_pos Kp bp).le) measureReal_nonneg

theorem gate_of_quadratic {ε : ℝ} (ep : 0 < ε) (eh : ε < 1/2)
    (core : CriticalLower) (cap : QuadraticCost ε) : GateLower ε :=
  gate_of_signed core (signed_of_quadratic ep eh cap)

#print axioms critical_cost_zero
#print axioms gate_of_signed
#print axioms gate_of_quadratic
end KiwiLean.R404.Triangular.Nolin.Gates
