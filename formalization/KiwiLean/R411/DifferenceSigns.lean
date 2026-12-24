import KiwiLean.R411.DifferenceKernel

/-! # Passing a prescribed sign sequence to a common finite difference

At each order choose a step small enough for all the finitely many
sample intervals. A telescoping argument on each arithmetic progression
works even across nonsmooth knots.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Filter
open scoped Topology

def Signal (f : ℝ → ℝ) (s l : ℝ) (m : ℕ) :=
  ∃ x : ℕ → ℝ, (∀ i < m, x i < l) ∧ (∀ i, i+1 < m → x i < x (i+1)) ∧
    ∀ i < m, 0 < s*(-1)^i*f (x i)

def Drops (f : ℝ → ℝ) (s l : ℝ) (m : ℕ) :=
  ∃ x : ℕ → ℝ, (∀ i < m, x (i+1) ≤ l) ∧ (∀ i < m, x i < x (i+1)) ∧
    ∀ i < m, 0 < s*(-1)^i*(f (x i) - f (x (i+1)))

variable {f : ℝ → ℝ} {a b s l ε : ℝ} {m : ℕ}

theorem one_drop (hf : Continuous f) (hab : a < b) (hd : 0 < s*(f a-f b)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ x ∈ Ico a b, 0 < s*(f x-f (x+h)) := by
  have he : ∀ᶠ x in 𝓝 b, 0 < s*(f a-f x) :=
    (continuous_const.mul (continuous_const.sub hf)).continuousAt.eventually (lt_mem_nhds hd)
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  have hp := hh.1
  let k := ⌊(b-a)/h⌋₊
  have hk : (k:ℝ)*h ≤ b-a := (le_div_iff₀ hp).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab.le) hp.le))
  have hk' : b-a < (k+1:ℝ)*h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have ht : 0 < s*(f a-f (a+k*h)) := by
    apply @hu (a+k*h)
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hh.2]
  by_contra! hno
  have hi (i : ℕ) (hi : i ≤ k) : s*f a ≤ s*f (a+i*h) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hu' := mul_le_mul_of_nonneg_right
        (show (i:ℝ)+1 ≤ k by exact_mod_cast hi) hp.le
      have hh := hno (a+i*h) ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      linarith only [hh,ih (by omega)]
  linarith only [hi k le_rfl,ht]

theorem Drops.choose (h : Drops f s l m) (hf : Continuous f) (hε : 0 < ε) :
    ∃ r ∈ Ioo (0:ℝ) ε, Signal (fun t => f t - f (t+r)) s l m := by
  obtain ⟨x,hl,ho,hs⟩ := h
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i ∈ Iio m,
      ∃ t ∈ Ico (x i) (x (i+1)), 0 < s*(-1)^i*(f t - f (t+r)) :=
    (eventually_all_finite (finite_Iio m)).mpr fun i hi => one_drop hf (ho i hi) (hs i hi)
  obtain ⟨r,hr,ht⟩ := (he.and (Ioo_mem_nhdsGT hε)).exists
  have hu (i : ℕ) : ∃ t, i < m → t ∈ Ico (x i) (x (i+1)) ∧
      0 < s*(-1)^i*(f t - f (t+r)) := by
    by_cases hi : i < m
    · obtain ⟨t,hh⟩ := hr i hi
      exact ⟨t,fun _ => hh⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose t hv using hu
  exact ⟨r,ht,t,fun i hi => (hv i hi).1.2.trans_le (hl i hi),
    fun i hi => (hv i (by omega)).1.2.trans_le (hv (i+1) hi).1.1,
    fun i hi => (hv i hi).2⟩

theorem Signal.drops (h : Signal f s l (m+1)) : Drops f s l m := by
  obtain ⟨x,hl,ho,hs⟩ := h
  refine ⟨x,fun i hi => (hl _ (by omega)).le,fun i hi => ho _ (by omega),?_⟩
  intro i hi
  have h' := hs (i+1) (by omega)
  rw [pow_succ] at h'
  linarith only [h',hs i (by omega)]

theorem Signal.append (h : Signal f s l m) (hz : f l = 0) :
    ∃ x : ℕ → ℝ, (∀ i < m, x (i+1) ≤ l) ∧ (∀ i < m, x i < x (i+1)) ∧
      (∀ i < m, 0 < s*(-1)^i*(f (x i) - f (x (i+1)))) ∧ (0 < m → 0 < s*f (x 0)) := by
  obtain ⟨x,hl,ho,hs⟩ := h
  let u (i : ℕ) := if i < m then x i else l
  refine ⟨u,?_,?_,?_,?_⟩
  · intro i _
    unfold u
    split
    · exact (hl _ ‹_›).le
    · exact le_rfl
  · intro i hi
    rw [show u i = x i from ite_eq_left hi]
    unfold u
    split
    · exact ho _ ‹_›
    · exact hl _ hi
  · intro i hi
    rw [show u i = x i from ite_eq_left hi]
    unfold u
    split
    · have h' := hs (i+1) ‹_›
      rw [pow_succ] at h'
      linarith only [h',hs i hi]
    · rw [hz,sub_zero]
      exact hs i hi

  · intro hm
    simpa [u,hm] using hs 0 hm

theorem Signal.right (h : Signal f s l m) (hz : f l = 0) : Drops f s l m := by
  obtain ⟨x,hl,ho,hs,_⟩ := h.append hz
  exact ⟨x,hl,ho,hs⟩

theorem Signal.both (h : Signal f s l (m+1)) (hr : f l = 0)
    (hz : ∀ᶠ t in atBot, f t = 0) :
    Drops f (-s) l (m+2) := by
  obtain ⟨x,hl,ho,hs,hp⟩ := h.append hr
  specialize hp (by omega)
  obtain ⟨t,ht,ht'⟩ := (hz.and (eventually_lt_atBot (x 0))).exists
  let y (i : ℕ) : ℝ := Nat.casesOn i t x
  refine ⟨y,?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact (ho 0 (by omega)).le.trans (hl 0 (by omega))
    | succ i => exact hl i (by omega)
  · intro i hi
    cases i with
    | zero => exact ht'
    | succ i => exact ho i (by omega)
  · intro i hi
    cases i with
    | zero =>
      change 0 < -s*(-1:ℝ)^0*(f t-f (x 0))
      simpa [ht]
    | succ i =>
      change 0 < -s*(-1:ℝ)^(i+1)*(f (x i)-f (x (i+1)))
      rw [pow_succ]
      linarith only [hs i (by omega)]

#print axioms Drops.choose
end KiwiLean.R411.Collar
