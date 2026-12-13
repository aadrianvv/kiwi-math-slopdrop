import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Abel

/-!
# Rational exact-order Fourier projection

Averages over shifts by multiples of a proper divisor have rational entries.
Subtracting all of these averaging projections leaves exactly the primitive frequencies.
-/

namespace KiwiLean.R001

open scoped BigOperators

variable {N : ℕ} [NeZero N]

/-- The average over shifts by multiples of `d`. Averaging over all `N` choices
of shift multiplier gives the subgroup average, including when shifts repeat. -/
noncomputable def shiftAverage {K : Type*} [Field K] (d : ℕ) (f : ZMod N → K)
    (x : ZMod N) : K :=
  (N : K)⁻¹ * ∑ a : ZMod N, f (x + (d : ZMod N) * a)

theorem dft_shift (f : ZMod N → ℂ) (t k : ZMod N) :
    ZMod.dft (fun x ↦ f (x + t)) k = ZMod.stdAddChar (t * k) * ZMod.dft f k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun x ↦ ?_)
  change _ = ZMod.stdAddChar (t * k) * (ZMod.stdAddChar (-((x+t)*k)) * f (x+t))
  simp only [← mul_assoc, ← AddChar.map_add_eq_mul, add_mul, neg_add]
  congr 2
  abel

theorem dft_shiftAverage (d : ℕ) (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (shiftAverage d f) k =
      if (d : ZMod N) * k = 0 then ZMod.dft f k else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have he : shiftAverage d f =
      (N : ℂ)⁻¹ • ∑ a : ZMod N, (fun x ↦ f (x + (d : ZMod N) * a)) := by
    funext x
    simp [shiftAverage, Finset.sum_apply]
  rw [he, map_smul, map_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, dft_shift]
  rw [← Finset.sum_mul]
  have hterm (a : ZMod N) : (d : ZMod N) * a * k = ((d : ZMod N) * k) * a := by
    ac_rfl
  simp only [hterm]
  by_cases hk : (d : ZMod N) * k = 0
  · simp [hk, ZMod.card, nsmul_eq_mul, hN]
  · have hs : ∑ a : ZMod N, ZMod.stdAddChar (((d : ZMod N) * k) * a) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hk)
    simp [hk, hs]


/-- Remove the Fourier modes fixed by at least one of the specified shifts. -/
noncomputable def removePeriods {K : Type*} [Field K] (ds : List ℕ)
    (f : ZMod N → K) : ZMod N → K :=
  match ds with
  | [] => f
  | d :: ds => removePeriods ds f - shiftAverage d (removePeriods ds f)

theorem dft_removePeriods (ds : List ℕ) (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (removePeriods ds f) k =
      if ∃ d ∈ ds, (d : ZMod N) * k = 0 then 0 else ZMod.dft f k := by
  induction ds with
  | nil => simp [removePeriods]
  | cons d ds ih =>
    simp only [removePeriods, map_sub, Pi.sub_apply, dft_shiftAverage,
      List.mem_cons, exists_eq_or_imp]
    by_cases hd : (d : ZMod N) * k = 0
    · simp [hd]
    · simp [hd, ih]

/-- Every proper positive divisor, without dependence on a particular ordering. -/
def properPeriods (N : ℕ) : List ℕ :=
  (List.range N).filter (fun d ↦ decide (0 < d ∧ d ∣ N))

omit [NeZero N] in
theorem mem_properPeriods (d : ℕ) :
    d ∈ properPeriods N ↔ d < N ∧ 0 < d ∧ d ∣ N := by
  simp [properPeriods]

theorem has_removed_period_iff (k : ZMod N) :
    (∃ d ∈ properPeriods N, (d : ZMod N) * k = 0) ↔ addOrderOf k ≠ N := by
  have hn : N • k = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hdiv : addOrderOf k ∣ N := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn
  constructor
  · rintro ⟨d, hd, hk⟩ h
    obtain ⟨hlt, hpos, _⟩ := (mem_properPeriods d).mp hd
    have hh : addOrderOf k ∣ d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (by rwa [nsmul_eq_mul])
    rw [h] at hh
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hh)
  · intro h
    refine ⟨addOrderOf k, (mem_properPeriods _).mpr ⟨?_, ?_, hdiv⟩, ?_⟩
    · exact lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos N) hdiv) h
    · exact Nat.pos_of_ne_zero (fun hz ↦ NeZero.ne N (by simpa [hz] using hdiv))
    · rw [← nsmul_eq_mul, addOrderOf_nsmul_eq_zero]

/-- The rational exact-order projector (also usable with complex coefficients). -/
noncomputable def exactOrder {K : Type*} [Field K] (f : ZMod N → K) : ZMod N → K :=
  removePeriods (properPeriods N) f

theorem dft_exactOrder (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (exactOrder f) k = if addOrderOf k = N then ZMod.dft f k else 0 := by
  simp only [exactOrder, dft_removePeriods, has_removed_period_iff]
  split <;> simp_all


theorem exactOrder_idempotent (f : ZMod N → ℂ) : exactOrder (exactOrder f) = exactOrder f := by
  apply ZMod.dft.injective
  funext k
  simp only [dft_exactOrder]
  split <;> simp_all

theorem cast_shiftAverage (d : ℕ) (f : ZMod N → ℚ) (x : ZMod N) :
    ((shiftAverage d f x : ℚ) : ℂ) = shiftAverage d (fun x ↦ (f x : ℂ)) x := by
  simp only [shiftAverage, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum]

theorem cast_removePeriods (ds : List ℕ) (f : ZMod N → ℚ) (x : ZMod N) :
    ((removePeriods ds f x : ℚ) : ℂ) = removePeriods ds (fun x ↦ (f x : ℂ)) x := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    simp only [removePeriods, Pi.sub_apply, Rat.cast_sub, cast_shiftAverage]
    have h : (fun x ↦ (↑(removePeriods ds f x) : ℂ)) =
        removePeriods ds (fun x ↦ (f x : ℂ)) := by
      funext y
      exact ih y
    rw [h, ih x]

theorem dft_rational_exactOrder (f : ZMod N → ℚ) (k : ZMod N) :
    ZMod.dft (fun x ↦ ((exactOrder f x : ℚ) : ℂ)) k =
      if addOrderOf k = N then ZMod.dft (fun x ↦ (f x : ℂ)) k else 0 := by
  have h : (fun x ↦ ((exactOrder f x : ℚ) : ℂ)) = exactOrder (fun x ↦ (f x : ℂ)) :=
    funext (cast_removePeriods (properPeriods N) f)
  rw [h, dft_exactOrder]


theorem shiftAverage_periodic {K : Type*} [Field K] (d : ℕ) (f : ZMod N → K) :
    Function.Periodic (shiftAverage d f) (d : ZMod N) := by
  intro x
  unfold shiftAverage
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun a ↦ ?_)
  change f ((x + (d : ZMod N)) + (d : ZMod N) * a) =
    f (x + (d : ZMod N) * (a + 1))
  rw [mul_add, mul_one]
  congr 1
  ac_rfl

theorem shiftAverage_eq_of_periodic (d : ℕ) (f : ZMod N → ℂ)
    (h : Function.Periodic f (d : ZMod N)) : shiftAverage d f = f := by
  funext x
  have ha (a : ZMod N) : f (x + (d : ZMod N) * a) = f x := by
    have hh := h.nsmul a.val x
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm] at hh
    exact hh
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [shiftAverage, ha, ZMod.card, nsmul_eq_mul, hn]

theorem dft_periodic_vanish (d : ℕ) (f : ZMod N → ℂ) (k : ZMod N)
    (hp : Function.Periodic f (d : ZMod N)) (hk : (d : ZMod N) * k ≠ 0) :
    ZMod.dft f k = 0 := by
  simpa only [shiftAverage_eq_of_periodic d f hp, ite_eq_right hk] using dft_shiftAverage d f k

/-- The subspace generated by functions of proper divisor periods. -/
noncomputable def lowerPeriodSpan (N : ℕ) [NeZero N] : Submodule ℚ (ZMod N → ℚ) :=
  Submodule.span ℚ { f | ∃ d ∈ properPeriods N, Function.Periodic f (d : ZMod N) }

theorem sub_removePeriods_mem (ds : List ℕ) (hs : ∀ d ∈ ds, d ∈ properPeriods N)
    (f : ZMod N → ℚ) : f - removePeriods ds f ∈ lowerPeriodSpan N := by
  induction ds with
  | nil => simp [removePeriods]
  | cons d ds ih =>
    have h₁ := ih (fun e he ↦ hs e (List.mem_cons_of_mem _ he))
    have h₂ : shiftAverage d (removePeriods ds f) ∈ lowerPeriodSpan N :=
      Submodule.subset_span ⟨d, hs d (List.mem_cons_self ..), shiftAverage_periodic d _⟩
    rw [removePeriods, sub_sub_eq_add_sub, add_comm, add_sub_assoc]
    exact (lowerPeriodSpan N).add_mem h₂ h₁

/-- The exact-order projection kills precisely the sum of proper-divisor period spaces. -/
theorem exactOrder_eq_zero_iff (f : ZMod N → ℚ) :
    exactOrder f = 0 ↔ f ∈ lowerPeriodSpan N := by
  constructor
  · intro h
    have hm : f - exactOrder f ∈ lowerPeriodSpan N :=
      sub_removePeriods_mem (properPeriods N) (fun _ hd ↦ hd) f
    simpa only [h, sub_zero] using hm
  · intro hf
    have key : ∀ k : ZMod N, addOrderOf k = N →
        ZMod.dft (fun x ↦ (f x : ℂ)) k = 0 := by
      intro k hk
      refine Submodule.span_induction (p := fun g _ ↦
        ZMod.dft (fun x ↦ (g x : ℂ)) k = 0) ?_ ?_ ?_ ?_ hf
      · intro g hg
        obtain ⟨d, hd, hp⟩ := hg
        apply dft_periodic_vanish d _ k (fun x ↦ congrArg (fun q : ℚ ↦ (q : ℂ)) (hp x))
        exact fun h ↦ ((has_removed_period_iff k).mp ⟨d, hd, h⟩) hk
      · have h : (fun x : ZMod N ↦ (((0 : ZMod N → ℚ) x : ℚ) : ℂ)) = 0 := by
          ext x
          simp
        rw [h, map_zero]; rfl
      · intro g h _ _ hg hh
        have hgh : (fun x ↦ (((g + h) x : ℚ) : ℂ)) =
            (fun x ↦ (g x : ℂ)) + (fun x ↦ (h x : ℂ)) := by ext x; simp
        rw [hgh, map_add, Pi.add_apply, hg, hh, add_zero]
      · intro c g _ hg
        have hcg : (fun x ↦ (((c • g) x : ℚ) : ℂ)) =
            (c : ℂ) • (fun x ↦ (g x : ℂ)) := by ext x; simp [smul_eq_mul]
        rw [hcg, map_smul, Pi.smul_apply, hg, smul_zero]
    have hv : (fun x ↦ ((exactOrder f x : ℚ) : ℂ)) = 0 := by
      apply ZMod.dft.injective
      funext k
      simp only [dft_rational_exactOrder, map_zero, Pi.zero_apply]
      split
      · exact key _ ‹_›
      · rfl
    funext x
    simpa using congrFun hv x

/-- The primitive frequency indices are the units, including for composite periods. -/
theorem fullOrder_iff_unit (k : ZMod N) : addOrderOf k = N ↔ IsUnit k := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k, ZMod.addOrderOf_coe _ (NeZero.ne N)]
  conv_rhs => rw [← ZMod.natCast_zmod_val k, ZMod.isUnit_iff_coprime]
  change N / N.gcd k.val = N ↔ k.val.gcd N = 1
  rw [Nat.gcd_comm k.val]
  constructor
  · intro h
    have hh := Nat.div_mul_cancel (Nat.gcd_dvd_left N k.val)
    rw [h] at hh
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos N) (hh.trans (Nat.mul_one N).symm)
  · intro h
    simp [h]

#print axioms fullOrder_iff_unit
#print axioms dft_rational_exactOrder
#print axioms exactOrder_idempotent
#print axioms exactOrder_eq_zero_iff

end KiwiLean.R001
