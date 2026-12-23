import KiwiLean.R404.Dec23RareSizeTransport
/-! Genuine total-variation comparison of the entire finite high-volume tail,
on the log-free scale-zero window, not only an individual interval. The only
external mathematical input is the sharp critical Euclidean one-arm limit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RecordCross
open scoped ENNReal Classical Topology BigOperators

theorem finite_tail_at_moving_sets {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (p:ℕ→Icc (0:ℝ) 1)(J:ℕ→Set ℕ)(ge:∀n,J n⊆Ici n)
    (small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0)):
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*((siteLaw (p n)).real (trueSizes (J n))-
      (siteLaw critical).real (trueSizes (J n)))) atTop (𝓝 0):=by
  let R(n:ℕ):ℝ:=(n:ℝ)^(48/91:ℝ)
  have rg:Tendsto R atTop atTop:=(tendsto_rpow_atTop (by norm_num:(0:ℝ)<48/91)).comp tendsto_natCast_atTop_atTop
  have dose(n:ℕ):(R n)^(91/96:ℝ)=sqrt n:=by
    rw [show R n=(n:ℝ)^(48/91:ℝ) from rfl,←Real.rpow_mul (Nat.cast_nonneg _),Real.sqrt_eq_rpow]
    norm_num
  have weight(n:ℕ):(R n)^armExponent=(n:ℝ)^(5/91:ℝ):=by
    rw [show R n=(n:ℝ)^(48/91:ℝ) from rfl,←Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1;norm_num [armExponent]
  have tilt:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *(R n)^(91/96:ℝ)) atTop (𝓝 0):=by simpa only [dose] using small
  obtain ⟨K,_Kp,bound⟩:=critical_finite_tail_upper_from_disk cp lim
  have rare:∀ᶠn:ℕ in atTop,(R n)^armExponent*(siteLaw critical).real (trueSizes (J n))≤K:=by
    filter_upwards [bound,eventually_gt_atTop (0:ℕ)] with n raw np
    rw [weight]
    have n0:0<(n:ℝ):=Nat.cast_pos.mpr np
    calc _≤(n:ℝ)^(5/91:ℝ)*(K*(n:ℝ)^(-(5/91:ℝ))):=
            mul_le_mul_of_nonneg_left ((rare_critical_size (ge n)).trans raw) (Real.rpow_nonneg n0.le _)
         _=K:=by rw [Real.rpow_neg n0.le];field_simp [(Real.rpow_pos_of_pos n0 (5/91:ℝ)).ne']
  simpa only [weight] using rare_finite_size_transport cp lim R rg p J tilt rare

theorem uniform_tail_total_variation {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (p:ℕ→Icc (0:ℝ) 1)(small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∀ᶠn:ℕ in atTop,∀J:Set ℕ,J⊆Ici n→
      (n:ℝ)^(5/91:ℝ)*|(siteLaw (p n)).real (trueSizes J)-(siteLaw critical).real (trueSizes J)|<ε:=by
  intro ε ep
  let cost(n:ℕ)(J:Set ℕ):ℝ:=(n:ℝ)^(5/91:ℝ)*|(siteLaw (p n)).real (trueSizes J)-(siteLaw critical).real (trueSizes J)|
  let bad(n:ℕ):Prop:=∃J:Set ℕ,J⊆Ici n ∧ ε≤cost n J
  let witness(n:ℕ):Set ℕ:=if h:bad n then Classical.choose h else ∅
  have legal(n:ℕ):witness n⊆Ici n:=by
    by_cases h:bad n
    · change (if h:bad n then Classical.choose h else ∅)⊆Ici n
      rw [dite_eq_left h];exact (Classical.choose_spec h).1
    · change (if h:bad n then Classical.choose h else ∅)⊆Ici n
      rw [dite_eq_right h];exact empty_subset _
  have law:=finite_tail_at_moving_sets cp lim p witness legal small
  filter_upwards [((tendsto_zero_iff_abs_tendsto_zero _).mp law).eventually (eventually_lt_nhds ep)] with n ok
  have cheap:cost n (witness n)<ε:=by
    simpa only [cost,Function.comp_apply,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (5/91:ℝ))] using ok
  intro J ge
  by_contra! h
  have fail:bad n:=⟨J,ge,h⟩
  have witnessEq:witness n=Classical.choose fail:=by unfold witness;rw [dite_eq_left fail]
  rw [witnessEq] at cheap
  exact (not_le_of_gt cheap) (Classical.choose_spec fail).2

#print axioms finite_tail_at_moving_sets
#print axioms uniform_tail_total_variation
end KiwiLean.R404.Triangular.BoardExposure