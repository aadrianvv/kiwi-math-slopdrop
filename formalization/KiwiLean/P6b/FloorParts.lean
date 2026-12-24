import KiwiLean.P6a.Layers
import KiwiLean.P6a.Chains
import KiwiLean.P6a.Rates
import Mathlib

/-! A floor construction for the interior P6b profile. Write t = k-1.
The profile may be fixed, or evaluated at p+(1-p)/n. No Stirling estimates. -/
namespace KiwiLean.P6b.FloorParts
open KiwiLean.P6a Finset Filter Topology
noncomputable section

def big (n : ℕ) (a : ℝ) : ℕ := ⌊(n:ℝ)*a⌋₊

def small (t n : ℕ) (a : ℝ) : ℕ := n - t * big n a

def error (n : ℕ) (a : ℝ) : ℝ := (n:ℝ)*a - big n a

def parts (t n : ℕ) (a : ℝ) : Fin (t+1) → ℕ :=
  Fin.snoc (fun _ : Fin t => big n a) (small t n a)

def collision (t n : ℕ) (a : ℝ) : ℕ := t * (big n a)^2 + (small t n a)^2

def weight (t n : ℕ) (a : ℝ) : ℕ := (big n a).factorial^t * (small t n a).factorial

variable {t n : ℕ} {a b p P : ℝ}

theorem error_bounds (n : ℕ) (ha : 0 ≤ a) : 0 ≤ error n a ∧ error n a < 1 := by
  unfold error big
  exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),
    by linarith only [Nat.lt_floor_add_one ((n:ℝ)*a)]⟩

theorem fits (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : (t:ℝ)*a+b = 1) :
    t*big n a ≤ n := by
  have he := (error_bounds n ha).1
  unfold error at he
  have h₁ := mul_le_mul_of_nonneg_left (sub_nonneg.mp he) (Nat.cast_nonneg (α:=ℝ) t)
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hb
  have h₃ := congrArg (fun x : ℝ => (n:ℝ)*x) hm
  have h : (t:ℝ) * big n a ≤ n := by linarith only [h₁,h₂,h₃]
  exact_mod_cast h

theorem small_eq (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : (t:ℝ)*a+b = 1) :
    (small t n a:ℝ) = (n:ℝ)*b + t*error n a := by
  rw [small, Nat.cast_sub (fits n ha hb hm), Nat.cast_mul]
  unfold error
  linear_combination -(n:ℝ)*hm

theorem parts_sum (hf : t*big n a ≤ n) : (∑ i, parts t n a i) = n := by
  rw [Fin.sum_univ_castSucc]
  simpa [parts, small, smul_eq_mul] using Nat.add_sub_of_le hf

theorem parts_sq (t n : ℕ) (a : ℝ) : (∑ i, (parts t n a i)^2) = collision t n a := by
  rw [Fin.sum_univ_castSucc]
  simp [parts, collision, smul_eq_mul]

theorem parts_prod (t n : ℕ) (a : ℝ) :
    (∏ i, (parts t n a i).factorial) = weight t n a := by
  rw [Fin.prod_univ_castSucc]
  simp [parts, weight]

/-- Exact error formula, valid at fixed and moving profiles. -/
theorem collision_exact (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : (t:ℝ)*a+b = 1) (hp : (t:ℝ)*a^2+b^2 = P) :
    (collision t n a:ℝ) = P*(n:ℝ)^2 -
      2*(n:ℝ)*t*(a-b)*error n a + (t:ℝ)*((t:ℝ)+1)*(error n a)^2 := by
  rw [collision,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    small_eq n ha hb hm,← hp]
  unfold error
  ring

/-- Only the linear threshold 2n(a-b) ≥ t+1 is needed for feasibility. -/
theorem collision_le (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : (t:ℝ)*a+b = 1) (hp : (t:ℝ)*a^2+b^2 = P)
    (hg : (t:ℝ)+1 ≤ 2*(n:ℝ)*(a-b)) :
    (collision t n a:ℝ) ≤ P*(n:ℝ)^2 := by
  rw [collision_exact n ha hb hm hp]
  obtain ⟨he,he'⟩ := error_bounds n ha
  have h₁ : ((t:ℝ)+1)*error n a ≤ 2*(n:ℝ)*(a-b) :=
    (mul_le_of_le_one_right (by positivity) he'.le).trans hg
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) he)
  linarith only [h₂]

/-- With n(a-b) ≥ t+1 the final part really is the unique smaller size. -/
theorem small_ordered (hn : 0 < n) (hb : 0 < b) (hab : b < a)
    (hm : (t:ℝ)*a+b = 1) (hg : (t:ℝ)+1 ≤ (n:ℝ)*(a-b)) :
    0 < small t n a ∧ small t n a < big n a := by
  have ha := (hb.trans hab).le
  have hs := small_eq n ha hb.le hm
  obtain ⟨he,he'⟩ := error_bounds n ha
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) he
  have hp : (0:ℝ) < small t n a := by
    rw [hs]
    exact add_pos_of_pos_of_nonneg (by positivity) hh
  have ht := mul_lt_mul_of_pos_left he' (show 0 < (t:ℝ)+1 by positivity)
  have hl : (small t n a:ℝ) < big n a := by
    unfold error at hs ht
    linarith only [hs,ht,hg]
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hl⟩

/-- Feasibility at the actual comparison thresholds, not merely at a
limiting density. The factorial factors are explicit in both directions. -/
theorem constructions (hf : t*big n a ≤ n)
    (hc : (collision t n a:ℝ) ≤ p*(n:ℝ)^2 + (1-p)*n) :
    (∃ c e : ℕ, Realizes n c e ∧ (1-p)*(n.choose 2:ℝ) ≤ c ∧
      2*c + collision t n a = n^2 ∧ weight t n a ≤ e) ∧
    (∃ c e : ℕ, Realizes n c e ∧ (c:ℝ) ≤ p*(n.choose 2:ℝ) ∧
      2*c + n = collision t n a ∧ e * weight t n a ≤ n.factorial) := by
  have hs := parts_sum hf
  constructor
  · obtain ⟨c,e,hR,hcount,hfac⟩ := realizes_layers (parts t n a) hs
    rw [parts_sq] at hcount
    rw [parts_prod] at hfac
    refine ⟨c,e,hR,?_,hcount,hfac⟩
    have H : 2*(c:ℝ) + collision t n a = (n:ℝ)^2 := by exact_mod_cast hcount
    rw [Nat.cast_choose_two]
    linarith only [H,hc]
  · obtain ⟨c,e,hR,hcount,hfac⟩ := disjoint_chains (parts t n a) hs.symm
    rw [parts_sq] at hcount
    rw [parts_prod] at hfac
    refine ⟨c,e,hR,?_,hcount,hfac⟩
    have H : 2*(c:ℝ) + n = collision t n a := by exact_mod_cast hcount
    rw [Nat.cast_choose_two]
    linarith only [H,hc]

theorem extrema (hf : t*big n a ≤ n)
    (hc : (collision t n a:ℝ) ≤ p*(n:ℝ)^2 + (1-p)*n) :
    weight t n a ≤ fPlus n (1-p) ∧ fMinus n p * weight t n a ≤ n.factorial := by
  obtain ⟨⟨c,e,hR,hc',_,he⟩,⟨d,f,hS,hd,_,hf'⟩⟩ := constructions hf hc
  have hmax : e ≤ fPlus n (1-p) := le_csSup (bounded_extensions n (1-p)) ⟨c,hR,hc'⟩
  have hmin : fMinus n p ≤ f := Nat.sInf_le ⟨d,hS,hd⟩
  exact ⟨he.trans hmax, (Nat.mul_le_mul_right _ hmin).trans hf'⟩

/-- Finite threshold at any parameter whose collision fits the target.
Both P=p and P=p+(1-p)/n are allowed. -/
theorem finite_threshold (hn : 0 < n) (hb : 0 < b) (hab : b < a)
    (hm : (t:ℝ)*a+b = 1) (hp : (t:ℝ)*a^2+b^2 = P)
    (hfit : P*(n:ℝ)^2 ≤ p*(n:ℝ)^2 + (1-p)*n)
    (hg : (t:ℝ)+1 ≤ (n:ℝ)*(a-b)) :
    0 < small t n a ∧ small t n a < big n a ∧
    (collision t n a:ℝ) ≤ P*(n:ℝ)^2 ∧
    weight t n a ≤ fPlus n (1-p) ∧ fMinus n p * weight t n a ≤ n.factorial := by
  have ha := (hb.trans hab).le
  have hcol := collision_le ha hb.le hm hp (show (t:ℝ)+1 ≤ 2*(n:ℝ)*(a-b) by
    linarith only [hg,Nat.cast_nonneg (α:=ℝ) t])
  obtain ⟨hpos,hlt⟩ := small_ordered hn hb hab hm hg
  exact ⟨hpos,hlt,hcol,extrema (fits n ha hb.le hm) (hcol.trans hfit)⟩

private theorem eventually_gap (t : ℕ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ (t:ℝ)+1 ≤ (n:ℝ)*g := by
  obtain ⟨N,hN⟩ := exists_nat_gt (((t:ℝ)+1)/g)
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_ge_atTop N] with n hn h
  exact ⟨hn, ((div_lt_iff₀ hg).mp (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast h))).le⟩

/-- Fixed interior profile. No slack in the collision parameter is needed. -/
theorem eventual_fixed (ht : 0 < t) (hb : 0 < b) (hab : b < a)
    (hm : (t:ℝ)*a+b = 1) (hp : (t:ℝ)*a^2+b^2 = p) :
    ∀ᶠ n : ℕ in atTop, 0 < small t n a ∧ small t n a < big n a ∧
      (collision t n a:ℝ) ≤ p*(n:ℝ)^2 ∧
      weight t n a ≤ fPlus n (1-p) ∧ fMinus n p * weight t n a ≤ n.factorial := by
  have ha := hb.trans hab
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hta : a ≤ (t:ℝ)*a := by simpa using mul_le_mul_of_nonneg_right ht' ha.le
  have ha1 : a ≤ 1 := by linarith only [hm,hta,hb]
  have hb1 := hab.le.trans ha1
  have h1 := mul_le_mul_of_nonneg_left ha1 (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) ha.le)
  have h2 := mul_le_mul_of_nonneg_left hb1 hb.le
  have hle : p ≤ 1 := by linarith only [h1,h2,hm,hp]
  filter_upwards [eventually_gap t (sub_pos.mpr hab)] with n hn
  exact finite_threshold hn.1 hb hab hm hp
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg _))) hn.2

/-- The same construction at the moving profile p_n=p+(1-p)/n. Only
convergence to an interior pair and the two profile identities are needed. -/
theorem eventual_moving (t : ℕ) (p : ℝ) (u v : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hb : 0 < b) (hab : b < a)
    (hprof : ∀ᶠ n : ℕ in atTop, (t:ℝ)*u n+v n = 1 ∧
      (t:ℝ)*(u n)^2+(v n)^2 = p+(1-p)/n) :
    ∀ᶠ n : ℕ in atTop, 0 < small t n (u n) ∧ small t n (u n) < big n (u n) ∧
      (collision t n (u n):ℝ) ≤ (p+(1-p)/n)*(n:ℝ)^2 ∧
      weight t n (u n) ≤ fPlus n (1-p) ∧ fMinus n p * weight t n (u n) ≤ n.factorial := by
  have hg : 0 < (a-b)/2 := by linarith only [hab]
  have hl := (hu.sub hv).eventually_const_lt (show (a-b)/2 < a-b by linarith only [hab])
  filter_upwards [eventually_gap t hg,hl,hv.eventually_const_lt hb,hprof] with n hn hgap hpos hpr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn.1
  have H : (p+(1-p)/(n:ℝ))*(n:ℝ)^2 ≤ p*(n:ℝ)^2+(1-p)*n := by
    rw [add_mul,show (1-p)/(n:ℝ)*(n:ℝ)^2 = (1-p)*n by field_simp]
  have hbig := hn.2.trans (mul_le_mul_of_nonneg_left hgap.le hn'.le)
  exact finite_threshold hn.1 hpos (sub_pos.mp (hg.trans hgap)) hpr.1 hpr.2 H hbig

#print axioms collision_exact
#print axioms constructions
#print axioms finite_threshold
#print axioms eventual_fixed
#print axioms eventual_moving
end
end KiwiLean.P6b.FloorParts
