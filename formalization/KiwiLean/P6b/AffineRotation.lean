import Mathlib

/-! P6b §4: irrational rotation with a convergent phase shift. A small
nonzero step from Dirichlet's theorem works with either sign, so no
two-sided orbit or unproved recurrence of positive iterates is needed. -/
namespace KiwiLean.P6b.Rotation
open Filter
open scoped Topology
noncomputable section

private theorem forward (y l r d : ℝ) (hd : 0 < d) (hs : d < r-l) :
    ∃ (k : ℕ) (m : ℤ), l < y + k*d - m ∧ y + k*d - m < r := by
  let m := ⌈y-l⌉
  have hm : y-l ≤ m := Int.le_ceil _
  let x := ((m:ℝ)+l-y)/d
  have hx : 0 ≤ x := div_nonneg (by linarith only [hm]) hd.le
  have hlo : (m:ℝ)+l-y < ((⌊x⌋₊:ℝ)+1)*d :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one x)
  have hhi : (⌊x⌋₊:ℝ)*d ≤ (m:ℝ)+l-y := (le_div_iff₀ hd).mp (Nat.floor_le hx)
  refine ⟨⌊x⌋₊+1,m,?_⟩
  rw [Nat.cast_add_one]
  constructor <;> linarith only [hlo,hhi,hs]

private theorem advance (y l r d : ℝ) (hd : d ≠ 0) (hs : |d| < r-l) :
    ∃ (k : ℕ) (m : ℤ), l < y + k*d - m ∧ y + k*d - m < r := by
  rcases lt_or_gt_of_ne hd with h|h
  · rw [abs_of_neg h] at hs
    obtain ⟨k,m,h₁,h₂⟩ := forward (-y) (-r) (-l) (-d) (neg_pos.mpr h) (by linarith)
    refine ⟨k,-m,?_⟩
    rw [Int.cast_neg]
    constructor <;> linarith only [h₁,h₂]
  · rw [abs_of_pos h] at hs
    exact forward y l r d h hs

/-- Each tail of the forward orbit visits every open arc. -/
theorem affine_hit {a : ℝ} (ha : Irrational a) (b : ℝ) (N : ℕ) {l r : ℝ} (hlr : l < r) :
    ∃ n : ℕ, N ≤ n ∧ ∃ m : ℤ, l < (n:ℝ)*a+b-m ∧ (n:ℝ)*a+b-m < r := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨s,hs,hsmall⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_order.mp ht).2 (r-l) (sub_pos.mpr hlr))).exists
  obtain ⟨q,hq,_,hstep⟩ := Real.exists_nat_abs_mul_sub_round_le a hs
  let z : ℤ := round ((q:ℝ)*a)
  have hd : (q:ℝ)*a-z ≠ 0 := sub_ne_zero.mpr ((ha.natCast_mul hq.ne').ne_int z)
  obtain ⟨k,m,hlo,hhi⟩ := advance ((N:ℝ)*a+b) l r ((q:ℝ)*a-z) hd (hstep.trans_lt hsmall)
  refine ⟨N+k*q,Nat.le_add_right _ _,m+(k:ℤ)*z,?_⟩
  have he : ((N+k*q:ℕ):ℝ)*a+b-((m+(k:ℤ)*z:ℤ):ℝ) =
      (N:ℝ)*a+b+k*((q:ℝ)*a-z)-m := by
    push_cast
    ring
  rw [he]
  exact ⟨hlo,hhi⟩

/-- To survive the perturbation, use the middle half of a fixed arc
and start far enough out that the perturbation is smaller than its margin. -/
theorem phase_hit {a b : ℝ} {x : ℕ → ℝ} (ha : Irrational a)
    (hx : Tendsto (fun n ↦ x n - (n:ℝ)*a) atTop (𝓝 b))
    (N : ℕ) {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) :
    ∃ n : ℕ, N < n ∧ l < Int.fract (x n) ∧ Int.fract (x n) < r := by
  let δ := (r-l)/4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hu : l+δ < r-δ := by dsimp only [δ]; linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (((tendsto_order.mp hx).1 (b-δ) (by linarith)).and
      ((tendsto_order.mp hx).2 (b+δ) (by linarith)))
  obtain ⟨n,hn,m,hlo,hhi⟩ := affine_hit ha b (max K (N+1)) hu
  obtain ⟨he₀,he₁⟩ := hK n ((le_max_left _ _).trans hn)
  have ho : l < x n - m := by linarith only [he₀,hlo]
  have hi : x n - m < r := by linarith only [he₁,hhi]
  refine ⟨n,(le_max_right _ _).trans hn,?_⟩
  rw [← Int.fract_sub_intCast (x n) m, Int.fract_eq_self.mpr
    ⟨hl.trans ho.le,hi.trans_le hr⟩]
  exact ⟨ho,hi⟩

/-- Approach a specified phase from the right, with a separation from
the endpoint much larger than 1/n. The arcs are fixed before finding
the next index, so no inhomogeneous approximation rate is assumed. -/
theorem phase_subseq {a b : ℝ} {x : ℕ → ℝ} (ha : Irrational a)
    (hx : Tendsto (fun n ↦ x n - (n:ℝ)*a) atTop (𝓝 b))
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      (∀ j, θ < Int.fract (x (N j))) ∧
      StrictAnti (fun j ↦ Int.fract (x (N j))) ∧
      Tendsto (fun j ↦ Int.fract (x (N j))) atTop (𝓝 θ) ∧
      Tendsto (fun j ↦ (N j:ℝ)*(Int.fract (x (N j))-θ)) atTop atTop := by
  let B (k : ℕ) := θ+(1-θ)/((k:ℝ)+1)
  have hpos : 0 < 1-θ := sub_pos.mpr hθ'
  have hb (k : ℕ) : θ < B k := lt_add_of_pos_right _ (by positivity)
  have hdec : StrictAnti B := by
    intro i j hij
    have hc : (i:ℝ)+1 < (j:ℝ)+1 := by exact_mod_cast Nat.succ_lt_succ hij
    exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_left hpos (by positivity) hc)
  have hb₀ : B 0 = 1 := by
    unfold B
    rw [Nat.cast_zero,zero_add,div_one]
    ring
  have hone (k : ℕ) : B k ≤ 1 := (hdec.antitone (Nat.zero_le k)).trans_eq hb₀
  have ht : Tendsto B atTop (𝓝 θ) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1-θ)
    simpa only [B,← mul_div_assoc,mul_one,mul_zero,add_zero] using h.const_add θ
  have hex (k P : ℕ) : ∃ n : ℕ, P < n ∧
      B (k+1) < Int.fract (x n) ∧ Int.fract (x n) < B k ∧
      (k:ℝ) < (n:ℝ)*(Int.fract (x n)-θ) := by
    let u := B (k+1)-θ
    have hu : 0 < u := sub_pos.mpr (hb _)
    obtain ⟨n,hn,h₁,h₂⟩ := phase_hit ha hx (max P ⌈(k:ℝ)/u⌉₊)
      (hθ.trans (hb (k+1)).le) (hone k) (hdec (Nat.lt_succ_self k))
    have hk : (k:ℝ)/u < n := (Nat.le_ceil _).trans_lt
      (Nat.cast_lt.mpr ((le_max_right _ _).trans_lt hn))
    refine ⟨n,(le_max_left _ _).trans_lt hn,h₁,h₂,?_⟩
    exact ((div_lt_iff₀ hu).mp hk).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_sub h₁.le le_rfl) (Nat.cast_nonneg _))
  choose g hg using hex
  let N : ℕ → ℕ := fun k ↦ Nat.rec (motive := fun _ ↦ ℕ) (g 0 0) (fun j n ↦ g (j+1) n) k
  have hN : StrictMono N := strictMono_nat_of_lt_succ (fun j ↦ (hg (j+1) (N j)).1)
  have hi (k : ℕ) : B (k+1) < Int.fract (x (N k)) ∧ Int.fract (x (N k)) < B k ∧
      (k:ℝ) < (Nat.cast (N k) : ℝ)*(Int.fract (x (N k))-θ) := by
    cases k with
    | zero => exact (hg 0 0).2
    | succ k => exact (hg (k+1) (N k)).2
  have hl (k : ℕ) : θ < Int.fract (x (N k)) := (hb _).trans (hi k).1
  refine ⟨N,hN,hl,strictAnti_nat_of_succ_lt (fun k ↦
    (hi (k+1)).2.1.trans (hi k).1),?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun k ↦ (hl k).le) (fun k ↦ (hi k).2.1.le)
  · refine tendsto_atTop.mpr ?_
    intro z
    have hh : Tendsto (fun k : ℕ ↦ (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hh.eventually (eventually_ge_atTop z)] with k hk
    exact hk.trans (hi k).2.2.le

#print axioms affine_hit
#print axioms phase_subseq
end
end KiwiLean.P6b.Rotation
