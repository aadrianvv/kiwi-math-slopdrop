module

public import KiwiLean.AuditA3MassLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The degree induction for the sharp monic root-count period. -/

@[expose] public section
namespace KiwiLean.AuditA3

variable {p : ℕ} {m : ℕ → ℕ → ℚ} {v : ℕ → ℕ}

private theorem sum_map_order {α : Type*} (l : List α) (f g : α → ℚ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem sum_map_divide {α : Type*} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map fun a => f a/c).sum = (l.map f).sum/c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,add_div]

private theorem part_le_degree {d : ℕ} {l : List ℕ} (hs : Split p d l) {a : ℕ} (ha : a ∈ l) :
    a ≤ d := by
  have h := (List.perm_cons_erase ha).sum_eq
  rw [hs.2.2, List.sum_cons] at h
  omega

private theorem part_lt_degree {d : ℕ} {l : List ℕ} (hs : Split p d l) (hlen : 1 < l.length)
    {a : ℕ} (ha : a ∈ l) : a < d := by
  have h := (List.perm_cons_erase ha).sum_eq
  have hl := (List.perm_cons_erase ha).length_eq
  rw [hs.2.2, List.sum_cons] at h
  rw [List.length_cons] at hl
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil (l.erase a) (List.length_pos_iff.mp (by omega))
  have hpos := List.sum_pos_iff_exists_pos_nat.mpr ⟨b,hb,hs.2.1 b (List.mem_of_mem_erase hb)⟩
  omega

private theorem split_erase {d : ℕ} {l : List ℕ} (hs : Split p d l) {a : ℕ} (ha : a ∈ l) :
    Split p (d-a) (l.erase a) := by
  have hl := (List.perm_cons_erase ha).length_eq
  have h := (List.perm_cons_erase ha).sum_eq
  rw [List.length_cons] at hl
  rw [hs.2.2, List.sum_cons] at h
  exact ⟨by have := hs.1; omega, fun b hb => hs.2.1 b (List.mem_of_mem_erase hb), by omega⟩

private theorem score_erase {t : ℕ} {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    splitScore m t l = m a (t-a) + splitScore m t (l.erase a) := by
  exact (((List.perm_cons_erase ha).map (fun b => m b (t-b))).sum_eq)

private theorem mass_zero (laws : MassLaws p m v) {d : ℕ} (hd : 0 < d) : m d 0 = 1 :=
  (laws.saturation hd 0).mpr (Nat.zero_le _)

private theorem split_at_current (hp : 2 ≤ p) (laws : MassLaws p m v)
    {d k : ℕ} (hd : 0 < d) {l : List ℕ} (hs : Split p d l) :
    splitScore m k l / (p : ℚ) ≤ m d k := by
  by_cases hk : 0 < k
  · exact laws.recLower hd hk hs
  · have he : k = 0 := by omega
    subst k
    have hh : splitScore m 0 l = l.length := by
      unfold splitScore
      have hm : l.map (fun a => m a (0-a)) = l.map (fun _ => (1:ℚ)) :=
        List.map_congr_left (fun a ha => by simpa only [Nat.zero_sub] using mass_zero laws (hs.2.1 a ha))
      rw [hm]
      simp
    have hpQ : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    rw [hh,mass_zero laws hd,div_le_iff₀ hpQ,one_mul]
    exact_mod_cast hs.1

private theorem score_le_of_all_periodic (hp : 2 ≤ p) (laws : MassLaws p m v)
    {d k : ℕ} (hd : 0 < d)
    (ih : ∀ a < d, 0 < a → EventualPeriod p m v a)
    {l : List ℕ} (hs : Split p d l) (hlen : 1 < l.length)
    (hfits : ∀ a ∈ l, v (a-1)+2*a ≤ k+d) :
    splitScore m (k+d) l ≤ m d k := by
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hscore : splitScore m (k+d) l = (l.map fun a => m a (k+d-2*a)).sum / (p : ℚ) := by
    unfold splitScore
    rw [← sum_map_divide]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    have hh := hfits a ha
    rw [show k+d-a = (k+d-2*a)+a by omega]
    exact ih a (part_lt_degree hs hlen ha) (hs.2.1 a ha) _ (by omega)
  rw [hscore]
  apply le_trans _ (split_at_current hp laws hd hs)
  apply div_le_div_of_nonneg_right _ hpQ.le
  exact sum_map_order l _ _ (fun a ha => laws.antitone (hs.2.1 a ha)
    (show k-a ≤ k+d-2*a by have := part_le_degree hs ha; omega))

private theorem iterated_period {q k : ℕ} (hperiod : EventualPeriod p m v q)
    (hk : v (q-1) ≤ k) (j : ℕ) : m q (k+j*q) = m q k / (p : ℚ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← add_assoc, hperiod _ (by omega : v (q-1) ≤ k+j*q), ih, div_div, pow_succ]

private theorem prime_power_grows {p : ℕ} (hp : 2 ≤ p) (j : ℕ) (hj : 0 < j)
    (h : 3 ≤ p ∨ 2 ≤ j) : j+2 ≤ p^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h0 : j = 0
    · subst j
      simpa using (show 3 ≤ p by omega)
    by_cases h1 : j = 1
    · subst j
      simpa [pow_succ] using Nat.mul_le_mul hp hp
    have hj2 : 2 ≤ j := by omega
    have H := Nat.mul_le_mul (ih (by omega) (Or.inr hj2)) hp
    rw [pow_succ]
    omega

private theorem ratio_by_iterations (hp : 2 ≤ p) (laws : MassLaws p m v)
    {e q k : ℕ} (hq : 0 < q) (hqe : q < e)
    (hk : v (q-1) ≤ k) (hperiod : EventualPeriod p m v q)
    (h : 3 ≤ p ∨ 2*q ≤ e) :
    m q (k+e) ≤ (q : ℚ) / ((e : ℚ)+q) * m q k := by
  let j := e/q
  have hj : 0 < j := Nat.div_pos hqe.le hq
  have hpow : j+2 ≤ p^j := by
    apply prime_power_grows hp j hj
    exact h.imp_right ((Nat.le_div_iff_mul_le hq).mpr)
  have hjq : j*q ≤ e := Nat.div_mul_le_self e q
  have hgap : e < q*(j+1) := Nat.lt_mul_div_succ e hq
  have hb : e+q ≤ p^j*q := by
    calc
      e+q ≤ (j+2)*q := by
        rw [Nat.add_mul]
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q j] at hgap
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ hpow
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have heqQ : (0 : ℚ) < (e : ℚ)+q := by positivity
  have hfrac : (1 : ℚ)/(p : ℚ)^j ≤ (q : ℚ)/((e : ℚ)+q) := by
    apply (div_le_div_iff₀ (pow_pos hpQ _) heqQ).mpr
    rw [one_mul, mul_comm (q : ℚ)]
    exact_mod_cast hb
  calc
    m q (k+e) ≤ m q (k+j*q) := laws.antitone hq (Nat.add_le_add_left hjq _)
    _ = m q k / (p : ℚ)^j := iterated_period hperiod hk j
    _ = (1 / (p : ℚ)^j) * m q k := by rw [one_div, div_eq_mul_inv, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hfrac (laws.positive hq k).le

private theorem score_le_of_exception (hp : 2 ≤ p) (laws : MassLaws p m v)
    (binary : p = 2 → BinaryBridge m v)
    {d k : ℕ} (hd : 0 < d) (hk : v (d-1) ≤ k)
    (ih : ∀ a < d, 0 < a → EventualPeriod p m v a)
    {l : List ℕ} (hs : Split p d l) (hlen : 1 < l.length)
    {e : ℕ} (he : e ∈ l) (hex : k+d < v (e-1)+2*e) :
    splitScore m (k+d) l ≤ m d k := by
  let q := d-e
  have hepos := hs.2.1 e he
  have hed := part_lt_degree hs hlen he
  have hq : 0 < q := by dsimp [q]; omega
  have hsum : e+q = d := by dsimp [q]; omega
  have hqd : q < d := by omega
  have hqk : v (q-1) ≤ k := (laws.valuation_mono (by omega : q-1 ≤ d-1)).trans hk
  have hqe : q < e := by
    have hev : v (e-1) ≤ k := (laws.valuation_mono (by omega : e-1 ≤ d-1)).trans hk
    omega
  have hper := ih q hqd hq
  have hr : m q (k+e) ≤ (q : ℚ)/((e : ℚ)+q)*m q k := by
    by_cases h : 3 ≤ p ∨ 2*q ≤ e
    · exact ratio_by_iterations hp laws hq hqe hqk hper h
    · have hp2 : p = 2 := by omega
      have hper2 : EventualPeriod 2 m v q := hp2 ▸ hper
      exact binary hp2 hq hqe (by omega) (by rwa [hsum]) (by omega) hper2
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hrec := (div_le_iff₀ hpQ).mp
    (laws.recLower (d := q) (t := k+d) hq (by omega) (split_erase hs he))
  have hperiodApplication : m q (k+d) = m q (k+e) / (p : ℚ) := by
    rw [show k+d = (k+e)+q by omega, hper _ (by omega)]
  rw [hperiodApplication, div_mul_cancel₀ _ hpQ.ne'] at hrec
  have hblock := laws.block (d := e) (t := k+q) (L := d) hepos hd (by omega)
  rw [← hsum, Nat.cast_add] at hblock
  have heqQ : (0 : ℚ) < (e : ℚ)+q := by positivity
  have hfrac : (e : ℚ)/((e : ℚ)+q) + (q : ℚ)/((e : ℚ)+q) = 1 := by
    rw [← add_div, div_self heqQ.ne']
  have hh : (q : ℚ)/((e : ℚ)+q) ≤ 1-m e (k+q) := by linarith only [hfrac,hblock]
  have hprod := laws.product (e := e) (q := q) (k := k) (t := k+q) hepos hq (by omega)
  rw [hsum] at hprod
  rw [score_erase he, show k+d-e = k+q by omega]
  exact (add_le_add le_rfl hrec).trans ((add_le_add le_rfl
    (hr.trans (mul_le_mul_of_nonneg_right hh (laws.positive hq k).le))).trans hprod)

/-- Every degree has the stated normalized-mass period at and above its
factorial valuation threshold, given the exceptional binary ratio. -/
theorem eventual_period_mass (hp : 2 ≤ p) (laws : MassLaws p m v)
    (binary : p = 2 → BinaryBridge m v) (d : ℕ) (hd : 0 < d) :
    EventualPeriod p m v d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k hk
    have hkd : 0 < k+d := by omega
    apply le_antisymm
    · apply laws.recUpper hd hkd
      intro l hs
      cases l with
      | nil =>
        have h := hs.2.2
        simp at h
        omega
      | cons a l =>
        cases l with
        | nil =>
          have h : a = d := by simpa using hs.2.2
          subst a
          simp [splitScore]
        | cons b l =>
          have hlen : 1 < (a :: b :: l).length := by simp
          by_cases hfits : ∀ e ∈ a :: b :: l, v (e-1)+2*e ≤ k+d
          · exact score_le_of_all_periodic hp laws hd ih hs hlen hfits
          · push Not at hfits
            obtain ⟨e,he,hlt⟩ := hfits
            exact score_le_of_exception hp laws binary hd hk ih hs hlen he hlt
    · have hsingle : Split p d [d] := by
        have h : 1 ≤ p := by omega
        simp [Split,hd,h]
      simpa [splitScore] using laws.recLower hd hkd hsingle

/-- Below the factorial threshold the degree-`(d-1)` child is saturated
and the degree-one child contributes positive mass. -/
theorem mass_strict_before_threshold (hp : 2 ≤ p) (laws : MassLaws p m v)
    {d k : ℕ} (hd : 0 < d) (hk : k < v (d-1)) :
    m d k / (p : ℚ) < m d (k+d) := by
  have hd1 : 0 < d-1 := by
    by_contra! hn
    rw [show d-1 = 0 by omega, laws.valuation_zero] at hk
    omega
  have hpQ : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hsat : m d k = 1 := (laws.saturation hd k).mpr
    ((Nat.le_of_lt hk).trans (laws.valuation_mono (by omega)))
  have hl : Split p d [d-1,1] := by
    refine ⟨hp, ?_, ?_⟩
    · simp [hd1]
    · simp
      omega
  have htop : m (d-1) (k+1) = 1 := (laws.saturation hd1 _).mpr (by omega)
  have hrec := laws.recLower (t := k+d) hd (by omega) hl
  have hscore : splitScore m (k+d) [d-1,1] = 1+m 1 (k+d-1) := by
    simp only [splitScore,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [show k+d-(d-1) = k+1 by omega, htop]
  rw [hscore] at hrec
  rw [hsat]
  exact (div_lt_div_of_pos_right (by have := laws.positive (by decide : 0 < 1) (k+d-1); linarith) hpQ).trans_le hrec

/-- Exact onset in normalized masses, conditional only on the reusable mass
laws and on the exceptional binary estimate. -/
theorem sharp_onset_mass (hp : 2 ≤ p) (laws : MassLaws p m v)
    (binary : p = 2 → BinaryBridge m v) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    m d (k+d) = m d k / (p : ℚ) ↔ v (d-1) ≤ k := by
  refine ⟨fun he => ?_, eventual_period_mass hp laws binary d hd k⟩
  by_contra! hn
  exact (mass_strict_before_threshold hp laws hd hn).ne he.symm

#print axioms eventual_period_mass
#print axioms mass_strict_before_threshold
#print axioms sharp_onset_mass

end KiwiLean.AuditA3
