import KiwiLean.P6b.PairMovement

/-! Exact two-part factorial baseline with q isolated vertices. -/
namespace KiwiLean.P6b.Deletion
open KiwiLean.P6a KiwiLean.P6b.FloorParts Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {p d : ℝ} {N m j : ℕ → ℕ} {x : ℕ → ℝ}

private theorem pair_sizes (hl : 1/2 < p) (hu : p < 1)
    (q : ℕ) (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hsize : ∀ᶠ i in atTop, m i + j i + q = N i)
    (hd : Tendsto (fun i ↦ (j i:ℝ) - (N i:ℝ)*smallMass 1 (x i)) atTop (𝓝 d)) :
    ∀ᶠ i in atTop, 0 < j i ∧ j i < m i := by
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  obtain ⟨hb,hba,_,hs,_⟩ := mass_equations (t := 1) le_rfl hlo hhi
  simp only [Nat.cast_one,one_mul] at hs
  have hn : Tendsto (fun i ↦ (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hc : Continuous (smallMass 1) := by unfold smallMass largeMass massGap; fun_prop
  have hj : Tendsto (fun i ↦ (j i:ℝ)/N i) atTop (𝓝 (smallMass 1 p)) := by
    have hh := (hd.div_atTop hn).add ((hc.tendsto p).comp hx)
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Function.comp_apply,sub_div,mul_div_cancel_left₀ _ hi.ne',sub_add_cancel]
  have hq := (hn.const_div_atTop (q:ℝ)).add (hj.const_mul 2)
  rw [zero_add] at hq
  filter_upwards [hsize,hn.eventually (eventually_gt_atTop 0),hj.eventually_const_lt hb,
    hq.eventually_lt_const (show 2*smallMass 1 p < 1 by linarith)] with i hi hn' hp hlt
  have hn'' : (m i:ℝ) + j i + q = N i := by exact_mod_cast hi
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ hn'] at hlt
  have hpos : (0:ℝ) < j i := by simpa using (lt_div_iff₀ hn').mp hp
  have hless : (j i:ℝ) < m i := by linarith only [hn'',hlt]
  exact ⟨Nat.cast_pos.mp hpos,Nat.cast_lt.mp hless⟩

/-- If j−n b(x) tends to d, then m!j!/(m+j)! divided by B(n,x)
tends to the exact two-part factor exp(-L d + A q). -/
theorem pair_baseline (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (q : ℕ) (hN : Tendsto N atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (hsize : ∀ᶠ i in atTop, m i + j i + q = N i)
    (hd : Tendsto (fun i ↦ (j i:ℝ) - (N i:ℝ)*smallMass 1 (x i)) atTop (𝓝 d)) :
    Tendsto (fun i ↦ (((m i).factorial:ℝ) * (j i).factorial / (m i+j i).factorial) /
      normalizer (prefactor 1) H (1/2) (N i) (x i)) atTop
      (𝓝 (Real.exp (-Real.log (largeMass 1 p / smallMass 1 p)*d + (-Real.log (largeMass 1 p))*q))) := by
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  let w (i : ℕ) := m i+j i
  let y (i : ℕ) := pairCollision (m i) (j i)
  have hw : Tendsto w atTop atTop := by
    refine tendsto_atTop.2 fun K ↦ ?_
    filter_upwards [hsize,hN.eventually (eventually_ge_atTop (K+q))] with i hi hN'
    unfold w
    omega
  obtain ⟨hy,hmove⟩ := pair_movement h hl hu q hN hx hsize hd
  have hs := pair_sizes hl hu q hN hx hsize hd
  have hf : Tendsto (fun i ↦ Int.fract ((w i:ℝ)*largeMass 1 (y i))) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
    filter_upwards [hs] with i hi
    exact (pair_integral hi.1 hi.2).1.symm
  have hfloor := floor_phase h (t := 1) le_rfl hlo hhi hw hy hf
  rw [mul_zero,Real.rpow_zero] at hfloor
  have hh := hfloor.mul hmove
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [hs,hsize,hy.eventually_const_lt hlo,hy.eventually_lt_const hhi]
    with i hi hsz h₁ h₂
  have hn : (N i:ℝ)-q = ((m i+j i:ℕ):ℝ) := by
    rw [← hsz,Nat.cast_add,add_sub_cancel_right]
  have hpos : 0 < normalizer (prefactor 1) H (1/2) ((m i+j i:ℕ):ℝ) (y i) := by
    have hwi : 0 < ((m i+j i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos (mul_pos (prefactor_pos (t := 1) le_rfl h₁ h₂)
      (Real.rpow_pos_of_pos hwi _)) (Real.exp_pos _)
  dsimp only [w,y] at hpos ⊢
  rw [hn,Nat.cast_one,(pair_integral hi.1 hi.2).2,Nat.cast_mul,
    ← mul_div_assoc,div_mul_cancel₀ _ hpos.ne']

#print axioms pair_baseline
end
end KiwiLean.P6b.Deletion
