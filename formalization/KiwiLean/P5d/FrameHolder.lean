import KiwiLean.P5d.FrameLimit

/-! Compact rectangle limits give a surjection from the selected
times to the whole unit interval. A lower dimension bound thus
follows directly from the Hölder image theorem, without introducing
a random probability measure on the coding tree. -/
namespace KiwiLean.P5d.Tree
open Filter Real
open scoped Topology ENNReal NNReal Classical
noncomputable section

variable {d : ℕ} {f : WalkPath d} {q p : ℕ → ℕ} {b : ℝ≥0}

def shrinkToZero (q : ℕ → ℕ) := Tendsto (fun n ↦ 1/(q n:ℝ)) atTop (𝓝 0)

def Tower.target (A : Tower f q p) (x : ↥unitInterval) : ↥unitInterval :=
  if h : x ∈ A.times then (A.mem_times h).choose else 0

theorem Tower.selected (A : Tower f q p) {x : ↥unitInterval} (hx : x ∈ A.times) :
    (x,A.target x) ∈ A.graph := by
  rw [Tower.target,dite_eq_left hx]
  exact (A.mem_times hx).choose_spec

theorem Tower.image (A : Tower f q p) (hp : shrinkToZero p) :
    (fun x ↦ (A.target x:ℝ)) '' A.times = Set.Icc 0 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,_,rfl⟩
    exact (A.target x).property
  intro t ht
  let y : ↥unitInterval := ⟨t,ht⟩
  obtain ⟨x,hx⟩ := A.onto y
  have hx' : x ∈ A.times := ⟨(x,y),hx,rfl⟩
  refine ⟨x,hx',?_⟩
  suffices A.target x = y from congrArg Subtype.val this
  by_contra hn
  obtain ⟨n,hn'⟩ := (hp.eventually_lt_const (dist_pos.mpr hn)).exists
  have hq := A.qpos n
  exact hn'.not_ge ((A.level n).close hq (A.ppos n)
    (Set.mem_iInter.mp (A.selected hx') n) (Set.mem_iInter.mp hx n)
    (by rw [dist_self]; positivity))

theorem first_scale (hq : shrinkToZero q) {N : ℕ}
    {r : ℝ} (hr : 0 < r) (hn : r < 1 / (q N:ℝ)) :
    ∃ n ≥ N, r < 1/(q n:ℝ) ∧ 1/(q (n+1):ℝ) ≤ r := by
  by_contra! hh
  have ht (n : ℕ) (h : N ≤ n) : r < 1/(q n:ℝ) := by
    induction n, h using Nat.le_induction with
    | base => exact hn
    | succ k hk ih => exact hh k hk ih
  obtain ⟨n,hn',hn''⟩ := ((eventually_ge_atTop N).and (hq.eventually_lt_const hr)).exists
  exact (ht n hn').not_ge hn''.le

theorem Tower.holder (A : Tower f q p) (hq : shrinkToZero q)
    (hh : ∀ᶠ n in atTop, 1/(p n:ℝ) ≤ (1/(q (n+1):ℝ))^(b:ℝ)) :
    ∃ C : ℝ≥0, HolderOnWith C b (fun x ↦ (A.target x:ℝ)) A.times := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  let r := 1/(q N:ℝ)
  have hq' := A.qpos N
  have hr : 0 < r := by unfold r; positivity
  let c := max 1 (r^(b:ℝ))⁻¹
  have hc : 1 ≤ c := le_max_left _ _
  have hc' : 0 ≤ c := zero_le_one.trans hc
  refine ⟨⟨c,hc'⟩,?_⟩
  intro x hx y hy
  by_cases he : x = y
  · subst y
    rw [edist_self]
    exact bot_le
  have hd : dist (A.target x) (A.target y) ≤ c*(dist x y)^(b:ℝ) := by
    rcases lt_or_ge (dist x y) r with h|h
    · obtain ⟨n,hn,h₁,h₂⟩ := first_scale hq (dist_pos.mpr he) h
      have hh' := (A.level n).close (A.qpos n) (A.ppos n)
        (Set.mem_iInter.mp (A.selected hx) n) (Set.mem_iInter.mp (A.selected hy) n) h₁
      refine hh'.trans ((hN n hn).trans ?_)
      exact (Real.rpow_le_rpow (by positivity) h₂ b.coe_nonneg).trans
        (le_mul_of_one_le_left (by positivity) hc)
    · have hdiam := cell_dist (by decide : 0 < 1) (cell_one (A.target x)) (cell_one (A.target y))
      rw [Nat.cast_one,div_one] at hdiam
      refine hdiam.trans ?_
      calc
        (1:ℝ) = (r^(b:ℝ))⁻¹ * r^(b:ℝ) := (inv_mul_cancel₀ (by positivity)).symm
        _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hr.le h b.coe_nonneg)
          (by positivity) hc'
  rw [edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg b.coe_nonneg]
  have he := ENNReal.ofReal_le_ofReal hd
  rw [ENNReal.ofReal_mul hc',ENNReal.ofReal_eq_coe_nnreal hc'] at he
  exact he

theorem Tower.dimension (A : Tower f q p) (hq : shrinkToZero q) (hp : shrinkToZero p)
    (hb : 0 < b) (hh : ∀ᶠ n in atTop, 1/(p n:ℝ) ≤ (1/(q (n+1):ℝ))^(b:ℝ)) :
    (b:ℝ≥0∞) ≤ dimH A.times := by
  obtain ⟨C,hC⟩ := A.holder hq hh
  have he : dimH (Set.Icc (0:ℝ) 1) = 1 := by
    have hu : (interior (Set.Icc (0:ℝ) 1)).Nonempty := by
      rw [interior_Icc]
      exact ⟨1/2,by norm_num,by norm_num⟩
    simpa using Real.dimH_of_nonempty_interior hu
  have hl := hC.dimH_image_le hb
  rw [A.image hp,he,ENNReal.le_div_iff_mul_le,one_mul] at hl
  exacts [hl, Or.inl (mt ENNReal.coe_eq_zero.1 hb.ne'),Or.inl ENNReal.coe_ne_top]

#print axioms Tower.dimension
end
end KiwiLean.P5d.Tree
