import KiwiLean.R007.PacketSmooth
import KiwiLean.R007.TailTicket
import KiwiLean.R007.IndependentSizeReserve

/-! Any comparison event measured by the two-wing *contrasts* leaves
all common minima exactly independent. Thus even after a rare
selection, original adjacent-pair area prices are uniformly Lipschitz
on the true integer lattice at the inverse squared CLT scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Sharp
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset Set
open scoped ENNReal NNReal Classical Topology

def dbl (ν : Measure ℕ) (n a : ℕ) := ν.real {j | a+2*j=n}

theorem dbl_gradient (ν : Measure ℕ) (L C : ℝ) (cp : 0 ≤ C)
    (H : ∀ n a b, L*|offsetPrice ν n a-offsetPrice ν n b| ≤ C*|(a:ℝ)-b|) (n a : ℕ) :
    L*|dbl ν (n+2) a-dbl ν n a| ≤ C := by
  by_cases par : a%2=n%2
  · have A : dbl ν (n+2) a = offsetPrice ν (n/2+1) (a/2) := by
      unfold dbl offsetPrice
      congr 1;ext j
      change a+2*j=n+2 ↔ j+a/2=n/2+1
      omega
    have B : dbl ν n a = offsetPrice ν (n/2+1) (a/2+1) := by
      unfold dbl offsetPrice
      congr 1;ext j
      change a+2*j=n ↔ j+(a/2+1)=n/2+1
      omega
    rw [A,B]
    have h := H (n/2+1) (a/2) (a/2+1)
    simpa only [Nat.cast_add,Nat.cast_one,sub_add_cancel_left,abs_neg,abs_one,mul_one,
      show (↑(a / 2):ℝ) -(↑(a/2)+1) = -1 by ring] using h
  · have A : {j:ℕ | a+2*j=n+2} = ∅ := by apply Set.eq_empty_of_forall_notMem;intro j hj;change a+2*j=n+2 at hj;omega
    have B : {j:ℕ | a+2*j=n} = ∅ := by apply Set.eq_empty_of_forall_notMem;intro j hj;change a+2*j=n at hj;omega
    simpa [dbl,A,B] using cp

theorem min_charge_push (q : Tilt) (d : ℕ) :
  MeasurePreserving (arrayMass : (Fin d → ℕ) → ℕ) (wingLaw q d) (packetLaw q 0 d) := by
  have hh : (arrayMass : (Fin d→ℕ)→ℕ)=blockCharge 1 :=by
    funext x;unfold arrayMass blockCharge;apply sum_congr rfl;intro i _
    rw [Nat.add_comm i.val 1]
  rw [hh]
  simpa only [bridgePacket,wingLaw,blockLaw,Nat.zero_add] using packet_charge_law q 0 d

theorem contrast_event_ae (q : Tilt) (d n : ℕ) (E : Set (Fin d → ℤ)) :
  let μ := pairLaw q d
  let ν := packetLaw (squaredTilt q) 0 d
  μ.real {v | contrastRow v ∈ E ∧ sizeOfArrays d v=n} =
    ∫ D in E, dbl ν n (areaBase D) ∂(contrastLaw q d) := by
  intro μ ν
  let S := {z : (Fin d→ℤ)×(Fin d→ℕ) | z.1∈E ∧ areaBase z.1+2*arrayMass z.2=n}
  have eq : {v : ArrayPair d | contrastRow v∈E ∧ sizeOfArrays d v=n} = splitRows ⁻¹' S := by
    ext v;change _ ↔ contrastRow v∈E ∧ areaBase (contrastRow v)+2*arrayMass (minimumRow v)=n
    rw [←area_joint];rfl
  rw [eq,measureReal_def,(every_signed_cut_and_independent_minimum q d).measure_preimage
    (Set.to_countable S).measurableSet.nullMeasurableSet,←measureReal_def,real_sections]
  rw [←integral_indicator (Set.to_countable E).measurableSet]
  apply integral_congr_ae;filter_upwards with D
  by_cases h : D∈E
  · rw [indicator_of_mem h];unfold dbl
    rw [measureReal_def (μ:=ν),←(min_charge_push (squaredTilt q) d).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet,←measureReal_def]
    congr 1;ext u;change (D∈E ∧ _) ↔ _;simp only [h,true_and];rfl
  · rw [indicator_of_notMem h]
    have empty : {y : Fin d→ℕ | (D,y)∈S}=∅ := by apply Set.eq_empty_of_forall_notMem;intro y hy;exact h hy.1
    rw [empty,measureReal_empty]

theorem square_tilt (M : ℝ) (h : 0 < M) :
    squaredTilt (boltzTilt M h) = boltzTilt (M/2) (by positivity) := by
  apply Subtype.ext
  change exp (-1/M)^2 = exp (-1/(M/2))
  rw [←exp_nat_mul];congr 1;push_cast;ring

theorem tracked_area_gradient :
    ∀ᶠ N : ℕ in atTop, ∀ {M : ℝ} (hM : 0 < M) {d : ℕ}, 2*N≤d →
      ((2*N:ℕ):ℝ) ≤ M/2 → ∀ (n : ℕ) (E : Set (Fin d→ℤ)),
      let q := boltzTilt M hM
      let F := fun j=> (pairLaw q d).real {v | contrastRow v∈E ∧ sizeOfArrays d v=j}
      (N:ℝ)^3 * |(F (n+2)+F (n+1)) - (F n+F (n+1))|
        ≤ smoothC*(contrastLaw q d).real E := by
  filter_upwards [packet_smooth] with N hn
  intro M hM d hd hN n E q F
  let ν := packetLaw (squaredTilt q) 0 d
  let κ := contrastLaw q d
  have sm (a : ℕ) : (N:ℝ)^3 * |dbl ν (n+2) a - dbl ν n a| ≤ smoothC := by
    apply dbl_gradient _ _ _ smooth_pos.le
    rw [show ν=packetLaw (boltzTilt (M/2) (by positivity)) 0 d by rw [←square_tilt]]
    exact hn (show 0<M/2 by positivity) hd (by simpa only [Nat.zero_add] using hN)
  have f (j : ℕ) : F j = ∫ D in E,dbl ν j (areaBase D) ∂κ := contrast_event_ae q d j E
  have I (j : ℕ) : IntegrableOn (fun D=>dbl ν j (areaBase D)) E κ := by
    exact (sections_integrable κ ν (fun D=>{u | areaBase D+2*u=j})).integrableOn
  rw [add_sub_add_right_eq_sub,f,f,←integral_sub (I _) (I _)]
  have p : 0 ≤ (N:ℝ)^3 := by positivity
  apply (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) p).trans
  rw [←integral_const_mul]
  apply (integral_mono ((((I _).sub (I n)).abs).const_mul _) (integrable_const _)
    (fun z=>sm (areaBase z))).trans_eq
  simp [κ,mul_comm]

#print axioms dbl_gradient
#print axioms tracked_area_gradient
end KiwiLean.R007.Switch.Low.Sharp

