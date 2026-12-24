import KiwiLean.R007.DominanceUpper

/-! # Exact area conditional on arbitrary tests of the two low wings

The first m coordinates may be examined together. An unused packet in
the first wing still pays for the lattice area, uniformly in the test.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier
open scoped ENNReal

def lowWings (m : ℕ) (u : DurfeeCode) : ArrayPair m :=
  (fun i => countX i.val u,fun i => countX i.val (flip u))

theorem prefix_ext {m w : ℕ} (x : ArrayPair m) (t : ArrayPair w) :
    lowWings m ⟨m+w,extendPair x t⟩ = x := by
  apply Prod.ext <;> funext i
  · have hi : i.val < m+w := by omega
    simp only [lowWings,countX,dite_eq_left hi,extendPair]
    exact Fin.append_left _ _ i
  · have hi : i.val < (flip ⟨m+w,extendPair x t⟩).d := by change i.val < m+w; omega
    change countX i.val (flip ⟨m+w,extendPair x t⟩) = _
    rw [countX,dite_eq_left hi]
    exact Fin.append_left x.2 t.2 i

private theorem packet_cap (M : ℝ) (P : 0 < M) (m w N : ℕ) (hn : 0 < N)
    (hf : 2*N ≤ w) (hl : ((m+2*N:ℕ):ℝ) ≤ 1*M) (s : ℕ) :
    (packetLaw (boltzTilt M P) m w).real {s} ≤ reservationConstant 1 / ((N:ℝ)*sqrt N) := by
  let q := boltzTilt M P
  let c := reservationConstant 1 / ((N:ℝ)*sqrt N)
  have np : 0 < (N:ℝ) := by positivity
  have hc : 0 ≤ c := div_nonneg (reservationConstant_pos _).le (by positivity)
  have hh (k : ℕ) : (packetLaw q m (2*N)).real {k} ≤ c := by
    have H := terminal_boltzmann_atom M P 1 N m hn hl k
    unfold c
    apply (le_div_iff₀ (mul_pos np (sqrt_pos.mpr np))).mpr
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    simpa only [packetLaw,q,mul_comm,mul_left_comm,mul_assoc] using H
  rw [show w=2*N+(w-2*N) by omega,packet_append_law]
  exact sum_atom_from_left _ _ hc hh s

private theorem extension_cap (M : ℝ) (P : 0 < M) (m w N : ℕ) (hn : 0 < N)
    (hf : 2*N ≤ w) (hl : ((m+2*N:ℕ):ℝ) ≤ 1*M) (s : ℕ) (v : ArrayPair m) :
    tailPairLaw (boltzTilt M P) m w {z | sizeOfArrays (m+w) (extendPair v z) = s} ≤
      ENNReal.ofReal (reservationConstant 1 / ((N:ℝ)*sqrt N)) := by
  let q := boltzTilt M P
  let f (z : ArrayPair w) := blockCharge (m+1) z.1
  let g (z : ArrayPair w) := blockCharge (m+1) z.2
  let T := (m+w)^2 + arrayMass v.1 + arrayMass v.2
  have hx (x : Fin m → ℕ) (y : Fin w → ℕ) :
      arrayMass (Fin.append x y) = arrayMass x + blockCharge (m+1) y := by
    unfold arrayMass blockCharge
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1; omega
  have he : {z : ArrayPair w | sizeOfArrays (m+w) (extendPair v z) = s} ⊆
      (fun z => f z + g z) ⁻¹' {s-T} := by
    intro z hz
    change sizeOfArrays _ _ = s at hz
    simp only [sizeOfArrays,extendPair,hx] at hz
    change f z + g z = s-T
    unfold f g T
    omega
  let ν := packetLaw q m w
  have law : MeasurePreserving (fun z => f z + g z) (tailPairLaw q m w)
      (sumChargeLaw ν ν) := by
    have H : MeasurePreserving (fun z : ℕ × ℕ => z.1+z.2) (ν.prod ν) (sumChargeLaw ν ν) :=
      ⟨by fun_prop,rfl⟩
    exact H.comp ((packet_charge_law q m w).prod (packet_charge_law q m w))
  apply (measure_mono he).trans
  rw [law.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  have hc := sum_atom_from_left ν ν
    (div_nonneg (reservationConstant_pos 1).le (by positivity)) (packet_cap M P m w N hn hf hl) (s-T)
  simpa only [ofReal_measureReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hc

theorem prefix_cap (M : ℝ) (P : 0 < M) (m d N : ℕ) (hn : 0 < N)
    (hf : m+2*N ≤ d) (hl : ((m+2*N:ℕ):ℝ) ≤ M) (s : ℕ) (E : Set (ArrayPair m)) :
    (pairLaw (boltzTilt M P) d).real
      {z | lowWings m ⟨d,z⟩ ∈ E ∧ sizeOfArrays d z = s} ≤
      reservationConstant 1 / ((N:ℝ)*sqrt N) * (pairLaw (boltzTilt M P) m).real E := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ d by omega)
  let q := boltzTilt M P
  let c := reservationConstant 1 / ((N:ℝ)*sqrt N)
  let L : Set (ArrayPair (m+w)) := {z | lowWings m ⟨m+w,z⟩ ∈ E ∧ sizeOfArrays (m+w) z = s}
  let A (v : ArrayPair m) := {z : ArrayPair w | extendPair v z ∈ L}
  have he : pairLaw q (m+w) L ≤ ENNReal.ofReal c * pairLaw q m E := by
    have hp := append_wing_pair_law q m w
    rw [← hp.measure_preimage (Set.to_countable L).measurableSet.nullMeasurableSet,
      Measure.prod_apply (Set.to_countable _).measurableSet]
    apply le_trans _ (lintegral_indicator_const (Set.to_countable E).measurableSet _).le
    apply lintegral_mono
    intro x
    change tailPairLaw q m w (A x) ≤ _
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h]
      apply le_trans _ (extension_cap M P m w N hn (by omega) (by simpa using hl) s x)
      exact measure_mono (fun _ hz => hz.2)
    rw [Set.indicator_of_notMem h]
    have hx : A x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      exact h (by simpa only [prefix_ext] using hz.1)
    rw [hx,measure_empty]
  have hc : 0 ≤ c := div_nonneg (reservationConstant_pos _).le (by positivity)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at hh
  exact hh

#print axioms prefix_cap
end KiwiLean.R007.Switch.Low
