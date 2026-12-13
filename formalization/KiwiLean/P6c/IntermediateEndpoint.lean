import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite algebra bounds for the intermediate vertices of the P6c degree simplex. -/

namespace KiwiLean.P6c

private theorem deficitPower_step (D : ℝ) (hD : 0 ≤ D) (hD' : D < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    (1-D/(n:ℝ))^n ≤ (1-D/(↑(n+1):ℝ))^(n+1) := by
  let a := 1-D/(n:ℝ)
  let b := 1-D/(↑(n+1):ℝ)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn1R : (0:ℝ) < ↑(n+1) := by positivity
  have hnOne : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := sub_pos.mpr ((div_lt_iff₀ hnR).mpr (by linarith))
  have hab : a ≤ b := by
    dsimp [a,b]
    rw [Nat.cast_add,Nat.cast_one]
    exact sub_le_sub_left (div_le_div_of_nonneg_left hD hnR (by linarith)) _
  have hb : 0 < b := ha.trans_le hab
  have hDmul : (n:ℝ)*(b-a)*b ≥ a*(1-b) := by
    have H : (n:ℝ)*(b-a) = 1-b := by
      dsimp [a,b]
      push_cast
      field_simp
      ring
    rw [H]
    have hb1 : b ≤ 1 := sub_le_self _ (div_nonneg hD hn1R.le)
    calc
      a*(1-b) = (1-b)*a := mul_comm _ _
      _ ≤ (1-b)*b := mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hb1)
  let x := (b-a)/a
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab) ha.le
  have hbax : b = (1+x)*a := by dsimp [x]; field_simp [ha.ne']; ring
  have hb1 : 1 ≤ (1+(n:ℝ)*x)*b := by
    dsimp [x]
    have H : (1+(n:ℝ)*((b-a)/a))*b*a = a*b+(n:ℝ)*(b-a)*b := by
      field_simp
    apply (le_of_mul_le_mul_right ?_ ha)
    rw [one_mul,H]
    nlinarith only [hDmul]
  calc
    a^n = 1 * a^n := (one_mul _).symm
    _ ≤ ((1+(n:ℝ)*x)*b)*a^n := mul_le_mul_of_nonneg_right hb1 (pow_nonneg ha.le _)
    _ ≤ ((1+x)^n*b)*a^n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) n) hb.le)
        (pow_nonneg ha.le _)
    _ = b * ((1+x)^n*a^n) := by ring
    _ = b^(n+1) := by rw [← mul_pow, ← hbax, pow_succ']

private theorem inversePower_lower (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (r : ℕ) :
    1+(r:ℝ)*x+(r:ℝ)*((r:ℝ)+1)*x^2/2 ≤ (1-x)⁻¹ ^ r := by
  have hp : 0 < 1-x := by linarith
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show (1-x)⁻¹ ^ (r+1) = ((1-x)⁻¹ ^ r) / (1-x) by rw [pow_succ, div_eq_mul_inv]]
    apply (le_div_iff₀ hp).mpr
    apply le_trans _ ih
    push_cast
    have H := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (r:ℝ)+1 by positivity)
      (show (0:ℝ) ≤ (r:ℝ)+2 by positivity)) (pow_nonneg hx 3)
    nlinarith only [H]

private theorem inverseDeficitPower_le_square (D : ℝ) (hD : 0 ≤ D) (hD' : D < 1)
    (s : ℕ) (hs : 2 ≤ s) :
    (1-D/(s:ℝ))⁻¹ ^ s ≤ (1-D/2)⁻¹ ^ 2 := by
  have hy : 0 < 1-D/2 := by linarith
  have h : (1-D/2)^2 ≤ (1-D/(s:ℝ))^s := by
    induction s, hs using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => exact ih.trans (deficitPower_step D hD hD' k (by omega))
  simpa only [inv_pow] using (inv_anti₀ (pow_pos hy 2) h)

/-- An intermediate vertex loses to the balanced vertex whenever its leading
value satisfies the initial-run chord bound. The combinatorial identification
of that value is a separate step. This comparison uses only finite algebra. -/
theorem intermediate_endpoint_gap (D F : ℝ) (hD : 0 < D) (hD' : D < 1)
    (s r : ℕ) (hs : 2 ≤ s) (hsr : s < r)
    (hF : F ≤ (1+(1-D/(s:ℝ))⁻¹ ^ s)/2) :
    F < (1-D/(r:ℝ))⁻¹ ^ r := by
  have hmid := inverseDeficitPower_le_square D hD.le hD' s hs
  have hy : 0 < 1-D/2 := by linarith
  have hsq : 0 < (1-D/2)^2 := pow_pos hy _
  have hpoly : (1-D/2)⁻¹ ^ 2 ≤ 1+D+2*D^2 := by
    rw [inv_pow, ← one_div]
    apply (div_le_iff₀ hsq).mpr
    have H := mul_nonneg (mul_nonneg (sq_nonneg D) (show 0 ≤ 1-D by linarith))
      (show 0 ≤ 5-2*D by linarith)
    nlinarith only [H]
  have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let x := D/(r:ℝ)
  have hx : 0 ≤ x := div_nonneg hD.le hr.le
  have hx' : x < 1 := (div_lt_one hr).mpr (hD'.trans_le (by exact_mod_cast (show 1≤r by omega)))
  have hb := inversePower_lower x hx hx' r
  have hDx : (r:ℝ)*x = D := by dsimp [x]; field_simp
  have hbal : 1+D+D^2/2 ≤ 1+(r:ℝ)*x+(r:ℝ)*((r:ℝ)+1)*x^2/2 := by
    rw [← hDx]
    nlinarith only [mul_nonneg hr.le (sq_nonneg x)]
  have hgap : 1+D/2+D^2 < 1+D+D^2/2 := by
    nlinarith only [mul_pos hD (sub_pos.mpr hD')]
  exact (show F ≤ 1+D/2+D^2 by linarith [hmid.trans hpoly]).trans_lt
    (hgap.trans_le (hbal.trans hb))

#print axioms intermediate_endpoint_gap

private theorem geometric_increment_bound (q : ℝ) (hq : 1 ≤ q) (n : ℕ) :
    q^n-1 ≤ (n:ℝ)*(q-1)*q^n := by
  have hq₀ : 0 ≤ q := by linarith
  have hq₁ : 0 ≤ q-1 := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have H := mul_le_mul_of_nonneg_right ih hq₀
    have H' := mul_nonneg hq₁ (sub_nonneg.mpr (one_le_pow₀ hq : 1 ≤ q^(n+1)))
    rw [pow_succ] at H' ⊢
    push_cast
    nlinarith only [H,H']

private theorem geometric_chord_mul (q : ℝ) (hq : 1 ≤ q) (t s : ℕ) (hts : t ≤ s) :
    (s:ℝ)*(q^t-1) ≤ (t:ℝ)*(q^s-1) := by
  induction s,hts using Nat.le_induction with
  | base => rfl
  | succ s hts ih =>
    have H := (geometric_increment_bound q hq t).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hts)
        (mul_nonneg (by positivity) (sub_nonneg.mpr hq)))
    rw [pow_succ]
    push_cast
    nlinarith only [H,ih]

/-- The discrete geometric chord averaged over any nonempty finite space.
The sole mean hypothesis is the exact initial-run mean for a uniform permutation. -/
theorem finite_geometric_run_bound {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (T : Ω → ℕ) (q : ℝ) (hq : 1 ≤ q) (s r : ℕ) (hs : 0 < s) (hsr : s < r)
    (hT : ∀ ω, T ω ≤ s)
    (hmean : (∑ ω, (T ω:ℝ)) / Fintype.card Ω = (s:ℝ)/((r:ℝ)-s+1)) :
    (∑ ω, q^(T ω)) / Fintype.card Ω ≤ (1+q^s)/2 := by
  classical
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hn : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hrR : (s:ℝ) + 1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt hsr
  have hh (ω : Ω) : q^(T ω) ≤ 1 + ((T ω:ℝ)/(s:ℝ))*(q^s-1) := by
    have H := geometric_chord_mul q hq (T ω) s (hT ω)
    have H' : ((T ω:ℝ)/(s:ℝ))*(q^s-1)*(s:ℝ) = (T ω:ℝ)*(q^s-1) := by
      field_simp
    apply le_of_mul_le_mul_right _ hsR
    rw [add_mul,one_mul,H']
    nlinarith only [H]
  have hsum : (∑ ω, q^(T ω)) ≤ Fintype.card Ω +
      (∑ ω, (T ω:ℝ)) / (s:ℝ)*(q^s-1) := by
    calc
      _ ≤ ∑ ω, (1+((T ω:ℝ)/(s:ℝ))*(q^s-1)) := Finset.sum_le_sum (fun ω _ ↦ hh ω)
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div]
        simp
  have hm := (div_eq_div_iff hn.ne' (by linarith : (r:ℝ)-s+1 ≠ 0)).mp hmean
  have hmax : (∑ ω, (T ω:ℝ)) / (s:ℝ) ≤ (Fintype.card Ω:ℝ)/2 := by
    apply (div_le_div_iff₀ hsR (by norm_num : (0:ℝ)<2)).mpr
    have hs0 : 0 ≤ (∑ ω, (T ω:ℝ)) := Finset.sum_nonneg (fun _ _ ↦ by positivity)
    nlinarith only [hm,mul_nonneg hs0 (show (0:ℝ) ≤ (r:ℝ)-s-1 by linarith)]
  apply (div_le_iff₀ hn).mpr
  have H := mul_le_mul_of_nonneg_right hmax (sub_nonneg.mpr (one_le_pow₀ hq : 1 ≤ q^s))
  linarith
#print axioms finite_geometric_run_bound

/-- In a uniform family of weak compositions the expected size of every
gap is the total divided by the number of gaps. -/
theorem weakComposition_mean (s : ℕ) {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    let C := {g : I → Fin (s+1) // ∑ j, (g j).val = s}
    (∑ g : C, ((g.val i).val:ℝ)) / Fintype.card C = (s:ℝ)/Fintype.card I := by
  classical
  let C := {g : I → Fin (s+1) // ∑ j, (g j).val = s}
  let v (g : C) (j : I) : ℝ := ((g.val j).val:ℝ)
  let gi : I → Fin (s+1) := fun j ↦ if j=i then ⟨s,Nat.lt_succ_self _⟩ else 0
  have hgi : (∑ j, (gi j).val) = s := by
    calc
      _ = ∑ j : I, (if j=i then s else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j=i <;> simp [gi,h]
      _ = _ := by simp
  let _ : Nonempty C := ⟨⟨gi,hgi⟩⟩
  let _ : Nonempty I := ⟨i⟩
  have hCn : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hIn : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hem (j : I) : (∑ g : C, v g j) = ∑ g : C, v g i := by
    let π : I ≃ I := Equiv.swap i j
    let move (g : C) : C := ⟨g.val ∘ π, by
      exact (Equiv.sum_comp π (fun k : I ↦ (g.val k).val)).trans g.property⟩
    have H : Function.Involutive move := by
      intro g
      apply Subtype.ext
      funext k
      simp [move,π,Function.comp_apply]
    let E : C ≃ C := ⟨move,move,H,H⟩
    have h := Equiv.sum_comp E (fun g : C ↦ v g i)
    have Hval (g : C) : v (E g) i = v g j := by
      change ((g.val (Equiv.swap i j i)).val:ℝ) = _
      rw [Equiv.swap_apply_left]
    simpa only [Hval] using h
  change (∑ g : C, v g i) / Fintype.card C = (s:ℝ)/Fintype.card I
  apply (div_eq_div_iff hCn hIn).mpr
  calc
    _ = ∑ j : I, ∑ g : C, v g i := by simp [mul_comm]
    _ = ∑ j : I, ∑ g : C, v g j := Finset.sum_congr rfl (fun j _ ↦ (hem j).symm)
    _ = ∑ g : C, ∑ j : I, v g j := Finset.sum_comm
    _ = _ := by
      have H (g : C) : (∑ j : I, v g j) = s := by
        simpa [v] using congrArg (fun n : ℕ ↦ (n:ℝ)) g.property
      simp [H,mul_comm]

#print axioms weakComposition_mean

/-- The uniform gap model at each intermediate vertex loses to the balanced
vertex. This does not assume the gap mean or a continuous approximation. -/
theorem weakComposition_intermediate_loses (D : ℝ) (hD : 0 < D) (hD' : D < 1)
    (s r : ℕ) (hs : 2 ≤ s) (hsr : s < r) :
    let I := Fin (r-s+1)
    let C := {g : I → Fin (s+1) // ∑ j, (g j).val = s}
    (∑ g : C, (1-D/(s:ℝ))⁻¹ ^ (g.val 0).val) / Fintype.card C <
      (1-D/(r:ℝ))⁻¹ ^ r := by
  classical
  let I := Fin (r-s+1)
  let C := {g : I → Fin (s+1) // ∑ j, (g j).val = s}
  let i : I := 0
  let gi : I → Fin (s+1) := fun j ↦ if j=i then ⟨s,Nat.lt_succ_self _⟩ else 0
  have hgi : (∑ j, (gi j).val) = s := by
    calc
      _ = ∑ j : I, (if j=i then s else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j=i <;> simp [gi,h]
      _ = _ := by rw [Finset.sum_ite_eq']; simp
  let _ : Nonempty C := ⟨⟨gi,hgi⟩⟩
  let T (g : C) := (g.val i).val
  let q := (1-D/(s:ℝ))⁻¹
  have hsR : (0:ℝ) < s := by exact_mod_cast (show 0<s by omega)
  have hDs : 0 < 1-D/(s:ℝ) := by
    apply sub_pos.mpr
    apply (div_lt_one hsR).mpr
    exact hD'.trans_le (by exact_mod_cast (show 1≤s by omega))
  have hq : 1 ≤ q := by
    change 1 ≤ (1-D/(s:ℝ))⁻¹
    rw [← one_div,le_div_iff₀ hDs,one_mul]
    exact sub_le_self _ (div_nonneg hD.le hsR.le)
  have H := weakComposition_mean s i
  have hcard : (Fintype.card I:ℝ) = (r:ℝ)-s+1 := by
    dsimp [I]
    rw [Fintype.card_fin,Nat.cast_succ,Nat.cast_sub hsr.le]
  have hmean : (∑ ω, (T ω:ℝ)) / Fintype.card C = (s:ℝ)/((r:ℝ)-s+1) := by
    rw [← hcard]
    exact H
  exact intermediate_endpoint_gap D _ hD hD' s r hs hsr
    (finite_geometric_run_bound T q hq s r (by omega) hsr
      (fun ω ↦ Nat.le_of_lt_succ (ω.val i).isLt) hmean)

#print axioms weakComposition_intermediate_loses
end KiwiLean.P6c
