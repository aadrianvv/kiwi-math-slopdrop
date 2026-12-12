import FiniteGroupMean
namespace KiwiLean.P3a
open scoped BigOperators

noncomputable def primitiveUnitsEquiv {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    (ZMod n)ˣ ≃ ↥(primitiveRoots n ℂ) := by
  classical
  let f (a : (ZMod n)ˣ) : ↥(primitiveRoots n ℂ) :=
    ⟨ζ ^ a.val.val, (mem_primitiveRoots (NeZero.pos n)).mpr
      (hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime a))⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    have H := congrArg Subtype.val hab
    change ζ^a.val.val=ζ^b.val.val at H
    have h := hζ.pow_inj (ZMod.val_lt a.val) (ZMod.val_lt b.val) H
    apply Units.ext
    exact ZMod.val_injective n h
  · intro z
    have hp := (mem_primitiveRoots (NeZero.pos n)).mp z.2
    obtain ⟨i,hi,hcop,he⟩ := hζ.isPrimitiveRoot_iff.mp hp
    refine ⟨ZMod.unitOfCoprime i hcop, Subtype.ext ?_⟩
    change ζ ^ ((ZMod.unitOfCoprime i hcop).val.val) = z.val
    rw [ZMod.coe_unitOfCoprime,ZMod.val_cast_of_lt hi,he]

theorem primitiveUnitsEquiv_apply_val {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (a : (ZMod n)ˣ) :
    (primitiveUnitsEquiv hζ a : ℂ) = ζ ^ a.val.val := rfl

noncomputable def primitiveAverage (n : ℕ) (f : ℂ→ℝ) : ℝ :=
  (∑ z ∈ primitiveRoots n ℂ,f z)/((primitiveRoots n ℂ).card:ℝ)

theorem primitiveAverage_units {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (f : ℂ→ℝ) :
    primitiveAverage n f = finiteMean (fun a : (ZMod n)ˣ => f (ζ^a.val.val)) := by
  classical
  unfold primitiveAverage finiteMean
  have hc : Fintype.card (ZMod n)ˣ = (primitiveRoots n ℂ).card := by
    exact (Fintype.card_congr (primitiveUnitsEquiv hζ)).trans (Fintype.card_coe _)
  rw [hc]
  congr 1
  rw [← Finset.sum_coe_sort]
  exact (Equiv.sum_comp (primitiveUnitsEquiv hζ) (fun z : ↥(primitiveRoots n ℂ) => f z)).symm

/-- Powering by k sends the uniform primitive n-th root average to the
uniform primitive n/gcd(n,k)-th root average. -/
theorem primitiveAverage_pow (n k : ℕ) (hn : 0<n) (f : ℂ→ℝ) :
    primitiveAverage n (fun z => f (z^k)) = primitiveAverage (n / n.gcd k) f := by
  let : NeZero n := ⟨hn.ne'⟩
  let ζ := Complex.exp (2*Real.pi*Complex.I/(n:ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  let m := n / n.gcd k
  have hm : 0<m := Nat.div_pos (Nat.gcd_le_left k hn) (Nat.gcd_pos_of_pos_left k hn)
  let : NeZero m := ⟨hm.ne'⟩
  let η := ζ^k
  have hη : IsPrimitiveRoot η m := hζ.pow_div_gcd k (Nat.gcd_pos_of_pos_left k hn).ne'
  let φ := ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k))
  have he (a : (ZMod n)ˣ) : (ζ^a.val.val)^k = η^(φ a).val.val := by
    have hv : (φ a).val.val = a.val.val % m := by
      change ((ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k)) a).val).val = _
      rw [ZMod.unitsMap_val,ZMod.cast_eq_val,ZMod.val_natCast]
    rw [hv,← pow_eq_pow_mod _ hη.pow_eq_one,← pow_mul,Nat.mul_comm a.val.val k,pow_mul]
  rw [primitiveAverage_units hζ,primitiveAverage_units hη]
  simp_rw [he]
  exact finiteMean_comp_surjective φ (ZMod.unitsMap_surjective _) (fun a : (ZMod m)ˣ => f (η^a.val.val))

#print axioms primitiveAverage_pow
end KiwiLean.P3a
