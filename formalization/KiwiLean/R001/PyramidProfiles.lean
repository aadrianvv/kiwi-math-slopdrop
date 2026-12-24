import KiwiLean.R001.QuasiIntegration
import KiwiLean.R001.PrimitivePyramids
import KiwiLean.R001.IntegerProfiles

/-! Exact constituent polynomials for the closed and half-open pyramid sums. -/
namespace KiwiLean.R001
open Finset Polynomial
noncomputable section

def strictPrefix (h : ℚ) (k : ℕ) : Finset ℕ := range (⌈h*(k:ℚ)⌉.toNat)

theorem mem_strictPrefix (h : ℚ) (hh : 0 ≤ h) (k a : ℕ) :
    a ∈ strictPrefix h k ↔ (a:ℚ) < h*k := by
  have hn := Int.ceil_nonneg (mul_nonneg hh (Nat.cast_nonneg k))
  rw [strictPrefix,mem_range,← Int.ofNat_lt,Int.toNat_of_nonneg hn,Int.lt_ceil]
  rfl

theorem floor_cast_eq_of_fract_zero (x : ℚ) (hx : Int.fract x = 0) : (⌊x⌋:ℚ) = x := by
  exact (sub_eq_zero.mp hx).symm

theorem floor_natCast_eq_of_fract_zero (x : ℚ) (hx : Int.fract x = 0) (hn : 0 ≤ x) :
    (⌊x⌋.toNat:ℚ) = x := by
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.floor_nonneg.mpr hn)]
  exact floor_cast_eq_of_fract_zero x hx

theorem prefix_sums_boundary (h : ℚ) (hh : 0 ≤ h) (k : ℕ) (D : ℕ → ℚ) :
    ∑ n ∈ closedPrefix h k, D n = (∑ n ∈ strictPrefix h k, D n) +
      (if Int.fract (h*(k:ℚ)) = 0 then D ⌊h*(k:ℚ)⌋.toNat else 0) := by
  have hn : 0 ≤ h*(k:ℚ) := mul_nonneg hh (Nat.cast_nonneg k)
  split_ifs with hz
  · have he := floor_natCast_eq_of_fract_zero _ hz hn
    have him : ⌊h*(k:ℚ)⌋.toNat ∉ strictPrefix h k := by
      rw [mem_strictPrefix h hh,he]
      exact lt_irrefl _
    have hi : closedPrefix h k = insert ⌊h*(k:ℚ)⌋.toNat (strictPrefix h k) := by
      ext a
      rw [mem_insert,mem_closedPrefix h hh,mem_strictPrefix h hh,← he]
      exact_mod_cast le_iff_eq_or_lt
    rw [hi,sum_insert him,add_comm]
  · have hs : strictPrefix h k = closedPrefix h k := by
      ext a
      rw [mem_closedPrefix h hh,mem_strictPrefix h hh]
      refine ⟨le_of_lt,fun ha ↦ lt_of_le_of_ne ha ?_⟩
      intro he
      apply hz
      rw [← he,← Int.cast_natCast,Int.fract_intCast]
    rw [hs,add_zero]

def extendedWeight (F : ℕ → ℚ) (s : ℕ) (z : ℤ) : ℚ :=
  F ((z % (s:ℤ)).toNat)

theorem extendedWeight_nat (F : ℕ → ℚ) (s n : ℕ)
    (hF : Function.Periodic F s) :
    extendedWeight F s (n:ℤ) = F n := by
  rw [extendedWeight,← Int.natCast_emod,Int.toNat_natCast]
  exact hF.map_mod_nat n

/-- Only dilations with integral height have a base slice. On those
dilations the residue is the normalized base's actual height, not k. -/
def boundaryProfile (h : ℚ) (d : ℕ) (F : ℕ → ℕ → ℚ) (s : ℕ → ℕ) (k : ℤ) : ℚ[X] :=
  if Int.fract (h*k) = 0 then
    ∑ i ∈ range (d+1), monomial i (extendedWeight (F i) (s i) ⌊h*k⌋ * h^i)
  else 0

theorem boundaryProfile_coeff (h : ℚ) (d : ℕ) (F : ℕ → ℕ → ℚ) (s : ℕ → ℕ) (k : ℤ)
    (j : ℕ) :
    (boundaryProfile h d F s k).coeff j =
      if Int.fract (h*k) = 0 ∧ j ≤ d then extendedWeight (F j) (s j) ⌊h*k⌋ * h^j else 0 := by
  classical
  by_cases hk : Int.fract (h*k) = 0
  · simp only [boundaryProfile,hk,ite_true,true_and,finsetSum_coeff,coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp
  · simp [boundaryProfile,hk]

theorem boundaryProfile_degree (h : ℚ) (d : ℕ) (F : ℕ → ℕ → ℚ) (s : ℕ → ℕ) (k : ℤ) :
    (boundaryProfile h d F s k).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [boundaryProfile_coeff,not_le_of_gt hj]

theorem boundaryProfile_coeff_periodic (h : ℚ) (d : ℕ) (F : ℕ → ℕ → ℚ) (s : ℕ → ℕ)
    (j : ℕ) (t : ℤ) (ht : ∃ z : ℤ, h*t/(s j:ℚ) = (z:ℚ)) (hs : 0 < s j) :
    Function.Periodic (fun k : ℤ ↦ (boundaryProfile h d F s k).coeff j) t := by
  obtain ⟨z,hz⟩ := ht
  have hs' : (s j:ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  have H := (div_eq_iff hs').mp hz
  have ht' : h*t = (((s j:ℤ)*z : ℤ):ℚ) := by
    exact H.trans (by push_cast; ring)
  intro k
  have he : h*(↑(k+t):ℚ) = h*k + (((s j:ℤ)*z : ℤ):ℚ) := by
    rw [Int.cast_add,mul_add,ht']
  change (boundaryProfile h d F s (k+t)).coeff j = (boundaryProfile h d F s k).coeff j
  rw [boundaryProfile_coeff,boundaryProfile_coeff,he,Int.fract_add_intCast,Int.floor_add_intCast]
  simp only [extendedWeight,Int.add_mul_emod_self_left]

theorem boundaryProfile_eval (h : ℚ) (hh : 0 ≤ h) (d : ℕ) (F : ℕ → ℕ → ℚ) (s : ℕ → ℕ)
    (hs : ∀ i ≤ d, Function.Periodic (F i) (s i)) (k : ℕ) :
    (boundaryProfile h d F s (k:ℤ)).eval (k:ℚ) =
      if Int.fract (h*(k:ℚ)) = 0 then
        ∑ i ∈ range (d+1), F i ⌊h*(k:ℚ)⌋.toNat * (⌊h*(k:ℚ)⌋.toNat:ℚ)^i else 0 := by
  have hn : 0 ≤ h*(k:ℚ) := mul_nonneg hh (Nat.cast_nonneg k)
  simp only [boundaryProfile,Int.cast_natCast]
  split_ifs with hz
  · rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hF := extendedWeight_nat (F i) (s i) ⌊h*(k:ℚ)⌋.toNat (hs i hi')
    rw [Int.toNat_of_nonneg (Int.floor_nonneg.mpr hn)] at hF
    rw [eval_monomial,hF,floor_natCast_eq_of_fract_zero _ hz hn,mul_pow,mul_assoc]
  · exact eval_zero

theorem closedPrefix_erase_zero (h : ℚ) (hh : 0 ≤ h) (k : ℕ) :
    (closedPrefix h k).erase 0 = Icc 1 (⌊h*(k:ℚ)⌋.toNat) := by
  ext n
  have hn := Int.floor_nonneg.mpr (mul_nonneg hh (Nat.cast_nonneg k))
  have hh' : (n:ℚ) ≤ h*k ↔ (n:ℤ) ≤ ⌊h*(k:ℚ)⌋ := by
    exact Int.le_floor.symm
  rw [mem_erase,mem_closedPrefix h hh,mem_Icc,hh',← Int.toNat_of_nonneg hn]
  exact ⟨fun h ↦ ⟨by omega,by exact_mod_cast h.2⟩,
    fun h ↦ ⟨by omega,by exact_mod_cast h.2⟩⟩

theorem strictPrefix_erase_zero (h : ℚ) (k : ℕ) :
    (strictPrefix h k).erase 0 = Ico 1 (⌈h*(k:ℚ)⌉.toNat) := by
  ext n
  simp only [strictPrefix,mem_erase,mem_range,mem_Ico]
  omega

/-- Both pyramid sums have constituent polynomials with the same constant
top coefficient. The period test preserves the full chain of input periods. -/
theorem integrate_pyramid_profiles (h : ℚ) (hh : 0 < h) (d : ℕ)
    (F : ℕ → ℕ → ℚ) (s : ℕ → ℕ) (D : ℕ → ℚ)
    (hs : ∀ i ≤ d, 0 < s i ∧ Function.Periodic (F i) (s i))
    (hD : ∀ n : ℕ, 0 < n → D n = ∑ i ∈ range (d+1), F i n*(n:ℚ)^i) :
    ∃ (E O : ℤ → ℚ[X]) (A : ℚ),
      (∀ k : ℕ, 0 < k →
        (E k).eval (k:ℚ) = 1 + ∑ n ∈ Icc 1 ⌊h*(k:ℚ)⌋.toNat, D n) ∧
      (∀ k : ℕ, 0 < k →
        (O k).eval (k:ℚ) = 1 + ∑ n ∈ Ico 1 ⌈h*(k:ℚ)⌉.toNat, D n) ∧
      (∀ k : ℤ, (E k).natDegree ≤ d+1 ∧ (O k).natDegree ≤ d+1 ∧
        (E k).coeff (d+1) = A ∧ (O k).coeff (d+1) = A) ∧
      (∀ j ≤ d, ∀ t : ℤ, (∀ i, j ≤ i → i ≤ d → ∃ z : ℤ, h*t/(s i:ℚ) = (z:ℚ)) →
        Function.Periodic (fun k : ℤ ↦ (E k).coeff j) t ∧
        Function.Periodic (fun k : ℤ ↦ (O k).coeff j) t) ∧
      ∀ k, O k = E k - boundaryProfile h d F s k := by
  obtain ⟨G,A,hG,hGdeg,hGper⟩ := integrate_periodic_profile h hh d F s hs
  let V (n : ℕ) := ∑ i ∈ range (d+1), F i n*(n:ℚ)^i
  let E (k : ℤ) := G k + C (1 - V 0)
  let O (k : ℤ) := E k - boundaryProfile h d F s k
  refine ⟨E,O,A,?_,?_,?_,?_,fun _ ↦ rfl⟩
  · intro k _
    have hz : 0 ∈ closedPrefix h k :=
      (mem_closedPrefix h hh.le k 0).mpr (by simpa using mul_nonneg hh.le (Nat.cast_nonneg k))
    have hsum := sum_erase_add (closedPrefix h k) V hz
    rw [closedPrefix_erase_zero h hh.le] at hsum
    have h' : (∑ n ∈ Icc 1 ⌊h*(k:ℚ)⌋.toNat, V n) =
        ∑ n ∈ Icc 1 ⌊h*(k:ℚ)⌋.toNat, D n :=
      sum_congr rfl fun n hn ↦ (hD n (mem_Icc.mp hn).1).symm
    rw [h'] at hsum
    change (G k + C (1 - V 0)).eval (k:ℚ) = _
    rw [eval_add,hG,eval_C]
    change (∑ n ∈ closedPrefix h k,V n) + (1-V 0) = _
    linarith only [hsum]
  · intro k hk
    have hk' : (0:ℚ) < k := by exact_mod_cast hk
    have hz : 0 ∈ strictPrefix h k :=
      (mem_strictPrefix h hh.le k 0).mpr (by simpa using mul_pos hh hk')
    have hsum := sum_erase_add (strictPrefix h k) V hz
    rw [strictPrefix_erase_zero h] at hsum
    have h' : (∑ n ∈ Ico 1 ⌈h*(k:ℚ)⌉.toNat, V n) =
        ∑ n ∈ Ico 1 ⌈h*(k:ℚ)⌉.toNat, D n :=
      sum_congr rfl fun n hn ↦ (hD n (mem_Ico.mp hn).1).symm
    rw [h'] at hsum
    change (G k + C (1 - V 0) - boundaryProfile h d F s k).eval (k:ℚ) = _
    rw [eval_sub,eval_add,hG,eval_C,boundaryProfile_eval h hh.le d F s (fun i hi ↦ (hs i hi).2)]
    change (∑ n ∈ closedPrefix h k,V n) + (1-V 0) -
      (if Int.fract (h*(k:ℚ)) = 0 then V ⌊h*(k:ℚ)⌋.toNat else 0) = _
    linarith only [hsum,prefix_sums_boundary h hh.le k V]
  · intro k
    have hE : (E k).natDegree ≤ d+1 := by
      apply (natDegree_add_le _ _).trans
      rw [natDegree_C]
      exact max_le (hGdeg k).1 (Nat.zero_le _)
    have hO : (O k).natDegree ≤ d+1 := by
      change ((E k) - boundaryProfile h d F s k).natDegree ≤ d+1
      rw [sub_eq_add_neg]
      apply (natDegree_add_le _ _).trans
      rw [natDegree_neg]
      exact max_le hE ((boundaryProfile_degree h d F s k).trans (Nat.le_succ d))
    have hEk : (E k).coeff (d+1) = A := by
      change (G k + C (1 - V 0)).coeff (d+1) = A
      rw [coeff_add,(hGdeg k).2,coeff_C]
      simp
    refine ⟨hE,hO,hEk,?_⟩
    change (E k - boundaryProfile h d F s k).coeff (d+1) = A
    rw [coeff_sub,hEk,coeff_eq_zero_of_natDegree_lt
      ((boundaryProfile_degree h d F s k).trans_lt (Nat.lt_succ_self _)),sub_zero]
  · intro j hj t ht
    have hE : Function.Periodic (fun k : ℤ ↦ (E k).coeff j) t := by
      intro k
      simp only [E,coeff_add]
      exact congrArg (· + (C (1-V 0)).coeff j) (hGper j hj t ht k)
    refine ⟨hE,?_⟩
    intro k
    simp only [O,coeff_sub]
    exact congrArg₂ (· - ·) (hE k)
      (boundaryProfile_coeff_periodic h d F s j t (ht j le_rfl hj) (hs j hj).1 k)

/-- The two endpoint conventions yield opposite fractional phases. This
uses an actual discrete sum, including the apex and the integral base gate. -/
theorem integrate_pyramid_const_top_phase (h : ℚ) (hh : 0 < h) (d : ℕ) (A : ℚ)
    (F : ℕ → ℕ → ℚ) (s : ℕ → ℕ) (D : ℕ → ℚ) (p : ℕ) (hp : 0 < p)
    (hs : ∀ i ≤ d, 0 < s i ∧ Function.Periodic (F i) (s i))
    (hpt : ∃ z : ℤ, h*(p:ℚ) = (z:ℚ))
    (hps : ∀ i ≤ d, ∃ z : ℤ, h*(p:ℚ)/(s i:ℚ) = (z:ℚ))
    (hD : ∀ n : ℕ, 0 < n → D n =
      A*(n:ℚ)^(d+1) + ∑ i ∈ range (d+1), F i n*(n:ℚ)^i) :
    ∃ (E O : ℤ → ℚ[X]),
      (∀ k : ℕ, 0 < k →
        (E k).eval (k:ℚ) = 1 + ∑ n ∈ Icc 1 ⌊h*(k:ℚ)⌋.toNat, D n) ∧
      (∀ k : ℕ, 0 < k →
        (O k).eval (k:ℚ) = 1 + ∑ n ∈ Ico 1 ⌈h*(k:ℚ)⌉.toNat, D n) ∧
      Function.Periodic E (p:ℤ) ∧ Function.Periodic O (p:ℤ) ∧
      (∀ k : ℤ, (E k).natDegree ≤ d+2 ∧ (O k).natDegree ≤ d+2 ∧
        (E k).coeff (d+2) = A*(h^(d+2)/(d+2:ℕ)) ∧
        (O k).coeff (d+2) = A*(h^(d+2)/(d+2:ℕ))) ∧
      ∀ k : ℤ,
        (E k).coeff (d+1) - (E 0).coeff (d+1) = -(A*h^(d+1)*Int.fract (h*k)) ∧
        (O k).coeff (d+1) - (O 0).coeff (d+1) = A*h^(d+1)*Int.fract (-(h*k)) := by
  let F' (i n : ℕ) := if i=d+1 then A else F i n
  let s' (i : ℕ) := if i=d+1 then 1 else s i
  have hs' (i : ℕ) (hi : i ≤ d+1) :
      0 < s' i ∧ Function.Periodic (F' i) (s' i) := by
    by_cases he : i=d+1
    · simp [s',F',he,Function.Periodic]
    · simpa only [s',F',ite_eq_right he] using hs i (by omega)
  have ht' (i : ℕ) (hi : i ≤ d+1) :
      ∃ z : ℤ, h*(p:ℚ)/(s' i:ℚ) = (z:ℚ) := by
    by_cases he : i=d+1
    · simpa [s',he] using hpt
    · simpa only [s',ite_eq_right he] using hps i (by omega)
  let V (n : ℕ) := A*(n:ℚ)^(d+1) + ∑ i ∈ range (d+1), F i n*(n:ℚ)^i
  have hv (n : ℕ) :
      ∑ i ∈ range (d+1+1), F' i n*(n:ℚ)^i = V n := by
    rw [sum_range_succ]
    have hsum : ∑ i ∈ range (d+1), F' i n*(n:ℚ)^i =
        ∑ i ∈ range (d+1), F i n*(n:ℚ)^i := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp only [F',ite_eq_right (by omega : i ≠ d+1)]
    rw [hsum]
    simp [V,F',add_comm]
  obtain ⟨E,O,B,hE,hO,hdeg,hper,hEO⟩ :=
    integrate_pyramid_profiles h hh (d+1) F' s' D hs' (fun n hn ↦ (hD n hn).trans (hv n).symm)
  obtain ⟨G,hG,hGdeg,hGphase,hGper⟩ := integrate_const_top_phase h hh d A F s hs
  let H (k : ℤ) := G k + C (1 - V 0)
  have hH (k : ℕ) (hk : 0 < k) : (H k).eval (k:ℚ) = (E k).eval (k:ℚ) := by
    rw [hE k hk]
    have hz : 0 ∈ closedPrefix h k :=
      (mem_closedPrefix h hh.le k 0).mpr (by simpa using mul_nonneg hh.le (Nat.cast_nonneg k))
    have hsum := sum_erase_add (closedPrefix h k) V hz
    rw [closedPrefix_erase_zero h hh.le] at hsum
    have h' : (∑ n ∈ Icc 1 ⌊h*(k:ℚ)⌋.toNat, V n) =
        ∑ n ∈ Icc 1 ⌊h*(k:ℚ)⌋.toNat, D n :=
      sum_congr rfl fun n hn ↦ (hD n (mem_Icc.mp hn).1).symm
    rw [h'] at hsum
    change (G k + C (1 - V 0)).eval (k:ℚ) = _
    rw [eval_add,eval_C,hG]
    change (∑ n ∈ closedPrefix h k, V n) + (1 - V 0) = _
    linarith only [hsum]
  have hHper : Function.Periodic H (p:ℤ) := by
    intro k
    exact congrArg (· + C (1-V 0)) (hGper (p:ℤ) (by simpa using hpt)
      (by simpa using hps) k)
  have hEP : Function.Periodic E (p:ℤ) := by
    intro k
    ext j
    by_cases hj : j ≤ d+1
    · exact (hper j hj (p:ℤ) (fun i _ hi ↦ by simpa using ht' i hi)).1 k
    · by_cases he : j = d+2
      · rw [he,(hdeg (k+p)).2.2.1,(hdeg k).2.2.1]
      · have hb : d+2 < j := by omega
        rw [coeff_eq_zero_of_natDegree_lt ((hdeg (k+p)).1.trans_lt hb),
          coeff_eq_zero_of_natDegree_lt ((hdeg k).1.trans_lt hb)]
  have hOP : Function.Periodic O (p:ℤ) := by
    intro k
    ext j
    by_cases hj : j ≤ d+1
    · exact (hper j hj (p:ℤ) (fun i _ hi ↦ by simpa using ht' i hi)).2 k
    · by_cases he : j = d+2
      · rw [he,(hdeg (k+p)).2.2.2,(hdeg k).2.2.2]
      · have hb : d+2 < j := by omega
        rw [coeff_eq_zero_of_natDegree_lt ((hdeg (k+p)).2.1.trans_lt hb),
          coeff_eq_zero_of_natDegree_lt ((hdeg k).2.1.trans_lt hb)]
  have he := periodic_polynomials_unique p hp H E hHper hEP hH
  have hTop (k : ℤ) : (E k).coeff (d+2) = A*(h^(d+2)/(d+2:ℕ)) := by
    rw [← he]
    change (G k + C (1 - V 0)).coeff (d+2) = _
    rw [coeff_add,(hGdeg k).2,coeff_C]
    simp
  have hPhase (k : ℤ) :
      (E k).coeff (d+1) - (E 0).coeff (d+1) = -(A*h^(d+1)*Int.fract (h*k)) := by
    rw [← he]
    change (G k + C (1 - V 0)).coeff (d+1) - (G 0 + C (1 - V 0)).coeff (d+1) = _
    rw [coeff_add,coeff_add,add_sub_add_right_eq_sub,hGphase]
    simp only [Int.cast_zero,mul_zero,Int.fract_zero,zero_sub,mul_neg]
  refine ⟨E,O,hE,hO,hEP,hOP,?_,?_⟩
  · intro k
    have h := hdeg k
    exact ⟨h.1,h.2.1,hTop k,h.2.2.2.trans (h.2.2.1.symm.trans (hTop k))⟩
  · intro k
    refine ⟨hPhase k,?_⟩
    rw [hEO,hEO,coeff_sub,coeff_sub]
    have hBoundary (l : ℤ) :
        (boundaryProfile h (d+1) F' s' l).coeff (d+1) =
          if Int.fract (h*l) = 0 then A*h^(d+1) else 0 := by
      rw [boundaryProfile_coeff]
      simp [F',extendedWeight]
    rw [hBoundary,hBoundary]
    simp only [Int.cast_zero,mul_zero,Int.fract_zero,ite_true]
    by_cases hz : Int.fract (h*k) = 0
    · have hneg : Int.fract (-(h*k)) = 0 := by
        rw [← floor_cast_eq_of_fract_zero _ hz,← Int.cast_neg,Int.fract_intCast]
      have hp := hPhase k
      rw [hz,mul_zero,neg_zero] at hp
      simp only [hz,hneg,mul_zero,ite_true]
      linarith only [hp]
    · rw [ite_eq_right hz,Int.fract_neg hz]
      have hp := hPhase k
      linarith only [hp,mul_sub (A*h^(d+1)) 1 (Int.fract (h*k)),
        mul_one (A*h^(d+1))]

/-- Exact periods for the lattice counts of an actual primitive pyramid,
as soon as the lower-dimensional normalized base has these periods. -/
theorem primitive_pyramid_profiles {J : Type*} [Fintype J]
    (f : (J → ℤ) →ₗ[ℤ] ℤ) (hf : Function.Surjective f)
    (F : Set (J → ℝ)) (hF : KiwiLean.Wave3_7.IsRationalPolytope F)
    (h : ℚ) (hh : 0 < h) (hplane : ∀ x ∈ F, realHeight f x = (h:ℝ)) :
    ∃ (d : ℕ) (Q : Set (Fin d → ℝ)), Fintype.card J = d+1 ∧
      KiwiLean.Wave3_7.IsRationalPolytope Q ∧
      ∀ (e : ℕ) (B : ℕ → ℕ → ℚ) (s : ℕ → ℕ),
      (∀ i ≤ e, 0 < s i ∧ Function.Periodic (B i) (s i)) →
      (∀ n : ℕ, 0 < n → (KiwiLean.Wave3_7.dilatedLattice n Q).ncard =
        ∑ i ∈ range (e+1), B i n*(n:ℚ)^i) →
      ∃ (E O : ℤ → ℚ[X]) (A : ℚ),
        (∀ k : ℕ, 0 < k → (E k).eval (k:ℚ) =
          (KiwiLean.Wave3_7.dilatedLattice k (radialPiece F (Set.Icc 0 1))).ncard) ∧
        (∀ k : ℕ, 0 < k → (O k).eval (k:ℚ) =
          (KiwiLean.Wave3_7.dilatedLattice k (radialPiece F (Set.Ico 0 1))).ncard) ∧
        (∀ k : ℤ, (E k).natDegree ≤ e+1 ∧ (O k).natDegree ≤ e+1 ∧
          (E k).coeff (e+1) = A ∧ (O k).coeff (e+1) = A) ∧
        ∀ j ≤ e, ∀ t : ℤ, (∀ i, j ≤ i → i ≤ e → ∃ z : ℤ, h*t/(s i:ℚ) = (z:ℚ)) →
          Function.Periodic (fun k : ℤ ↦ (E k).coeff j) t ∧
          Function.Periodic (fun k : ℤ ↦ (O k).coeff j) t := by
  obtain ⟨d,Q,hd,hQ,hcounts⟩ := primitive_pyramid_counts f hf F hF h hh hplane
  refine ⟨d,Q,hd,hQ,?_⟩
  intro e B s hs hB
  let D (n : ℕ) : ℚ := (KiwiLean.Wave3_7.dilatedLattice n Q).ncard
  obtain ⟨E,O,A,hE,hO,hdeg,hper,_⟩ := integrate_pyramid_profiles h hh e B s D hs hB
  refine ⟨E,O,A,?_,?_,hdeg,hper⟩
  · intro k hk
    rw [hE k hk,(hcounts k hk).1]
    have he : (k:ℝ)*(h:ℝ) = ((h*(k:ℚ):ℚ):ℝ) := by push_cast; ring
    rw [he,Rat.floor_cast]
    simp [D]
  · intro k hk
    rw [hO k hk,(hcounts k hk).2]
    have he : (k:ℝ)*(h:ℝ) = ((h*(k:ℚ):ℚ):ℝ) := by push_cast; ring
    rw [he,Rat.ceil_cast]
    simp [D]

#print axioms primitive_pyramid_profiles
#print axioms integrate_pyramid_const_top_phase
#print axioms integrate_pyramid_profiles
#print axioms boundaryProfile_coeff_periodic
#print axioms boundaryProfile_eval
end
end KiwiLean.R001
