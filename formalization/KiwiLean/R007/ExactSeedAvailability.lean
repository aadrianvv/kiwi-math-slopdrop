import KiwiLean.R007.ExactGlobalSmoothing

/-! No asymptotic formula is assumed: at the true area m+t the exact
distribution function of the first unfavorable count is
1 - p(m)/p(m+t) for every m>0 and t≥0. The size-one correction has
no dependence on the Durfee-side distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Seed

def firstLeft (u : DurfeeCode) := if h : 0 < u.d then u.counts.1 ⟨0,h⟩ else 0

theorem firstLeft_lift {m : ℕ} (hm : 0 < m) (t : ℕ) (u : atArea m) :
    firstLeft (lift hm t 0 u).val = firstLeft u.val+t := by
  have H := positive_side hm u
  simp [firstLeft,lift,place,inc,H]

theorem lift_zero_range {m : ℕ} (hm : 0 < m) (t : ℕ) :
    Set.range (lift hm t 0) = {u : atArea (m+t) | t ≤ firstLeft u.val} := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    change t ≤ firstLeft (lift hm t 0 v).val
    rw [firstLeft_lift]
    omega
  · intro hu
    have d := positive_side (Nat.add_pos_left hm t) u
    let j : Fin u.val.d := ⟨0,d⟩
    have h : t ≤ u.val.counts.1 j := by simpa [firstLeft,d,j] using hu
    let z : ArrayPair u.val.d := (dec j t u.val.counts.1,u.val.counts.2)
    have E := weighted_dec j t u.val.counts.1 (fun i => i.val+1) h
    change arrayMass z.1 + (0+1)*t = arrayMass u.val.counts.1 at E
    have hn : sizeOfArrays u.val.d u.val.counts=m+t := u.property
    have hz : sizeOfArrays u.val.d z=m := by
      unfold sizeOfArrays at hn ⊢
      change _+_+arrayMass u.val.counts.2=m
      omega
    let v : atArea m := ⟨⟨u.val.d,z⟩,hz⟩
    refine ⟨v,Subtype.ext ?_⟩
    change DurfeeCode.mk u.val.d (place _ z t 0) = u.val
    conv_rhs => rw [show u.val = DurfeeCode.mk u.val.d u.val.counts from rfl]
    apply congrArg (DurfeeCode.mk _)
    apply Prod.ext
    · change inc j (t-0) (dec j t u.val.counts.1)=u.val.counts.1
      simpa only [Nat.sub_zero] using inc_dec j t u.val.counts.1 h
    · funext i
      simp [place,z,inc]

theorem available_count {m : ℕ} (hm : 0 < m) (t : ℕ) :
    Nat.card {u : atArea (m+t) // t ≤ firstLeft u.val} = Nat.card (Nat.Partition m) := by
  change Nat.card (↑({u : atArea (m+t) | t ≤ firstLeft u.val} : Set _)) = _
  rw [←lift_zero_range hm t]
  exact (Nat.card_congr (Equiv.ofInjective _ (lift_inj hm t 0))).symm.trans
    (Nat.card_congr (codesAtSize m)).symm

theorem shortage_count {m : ℕ} (hm : 0 < m) (t : ℕ) :
    Nat.card {u : atArea (m+t) // firstLeft u.val < t} + Nat.card (Nat.Partition m) =
      Nat.card (Nat.Partition (m+t)) := by
  classical
  let : Finite (atArea (m+t)) := finite_atArea (m+t)
  rw [←available_count hm t,Nat.card_congr (codesAtSize (m+t)),add_comm,←Nat.card_sum]
  have E := Nat.card_congr (Equiv.sumCompl (fun u : atArea (m+t) => t ≤ firstLeft u.val))
  simpa only [not_le] using E

#print axioms shortage_count
end KiwiLean.R007.Switch.Seed
