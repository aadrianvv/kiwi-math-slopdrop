import KiwiLean.P6b.ChamberCover

/-! Asymptotic form of the multipartite estimate. The error depends only
on the common size scale, degree bound, lower part-size constant and k.
The index filter is arbitrary, so the estimate also applies on a subsequence. -/

namespace KiwiLean.P6b.Chamber
open KiwiLean.P6a KiwiLean.P6b.Tail Filter Topology
noncomputable section

/-- Number of unexposed slots reserved in each part. -/
def reserveSlots (c : ℝ) (n : ℕ) : ℕ := ⌈c * n / 2⌉₊

/-- The ratio in the geometric series after accounting for the chamber cost. -/
def exposureRate (k d L : ℕ) : ℝ :=
  (k : ℝ) ^ k * (((k ^ 2 * d : ℕ) : ℝ)) / L

def exposureExcess (k : ℕ) (r : ℝ) : ℝ :=
  (k : ℝ) * r / (1-r)

theorem reserve_lb (c : ℝ) (n : ℕ) : c * n / 2 ≤ (reserveSlots c n : ℝ) :=
  Nat.le_ceil _

theorem exposureRate_nonneg (k d L : ℕ) : 0 ≤ exposureRate k d L := by
  unfold exposureRate
  positivity

theorem exposureRate_le {c : ℝ} (hc : 0 < c) (k d : ℕ) {n L : ℕ}
    (hn : 0 < n) (hl : c * n / 2 ≤ (L : ℝ)) :
    exposureRate k d L ≤ (2 * (k : ℝ)^k * (k : ℝ)^2 / c) * ((d : ℝ) / n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold exposureRate
  rw [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ (k : ℝ)^k * ((k : ℝ)^2 * d) / (c * n / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hl
    _ = _ := by field_simp

private theorem reserve_fits {k d m n : ℕ} {c : ℝ}
    (hj : ((k*d : ℕ) : ℝ) ≤ c*n/2) (hm : c*n ≤ (m : ℝ)) :
    k*d + reserveSlots c n ≤ m := by
  have h₀ : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have h₁ : ((k*d : ℕ) : ℝ) ≤ m := by linarith
  have h₂ : k*d ≤ m := by exact_mod_cast h₁
  have h₃ : reserveSlots c n ≤ m - k*d := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub h₂]
    linarith
  omega

variable {α : Type*} {F : Filter α} {N Δ : α → ℕ} {c : ℝ}

/-- Once the defect is small relative to the common scale, J = kΔ and
L = ⌈cN/2⌉ fit simultaneously in every part of size at least cN. -/
theorem eventually_reserve (k : ℕ) (hc : 0 < c)
    (hN : Tendsto N F atTop)
    (hd : Tendsto (fun a ↦ (Δ a : ℝ) / N a) F (𝓝 0)) :
    ∀ᶠ a in F, 0 < reserveSlots c (N a) ∧
      c * N a / 2 ≤ (reserveSlots c (N a) : ℝ) ∧
      ∀ m : ℕ, c * N a ≤ (m : ℝ) → k * Δ a + reserveSlots c (N a) ≤ m := by
  have hk : Tendsto (fun _ : α ↦ (k : ℝ)) F (𝓝 (k : ℝ)) := tendsto_const_nhds
  have h : Tendsto (fun a ↦ (k : ℝ) * ((Δ a : ℝ) / N a)) F (𝓝 0) := by
    simpa only [mul_zero] using hk.mul hd
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℕ)),
    (tendsto_order.1 h).2 (c / 2) (by positivity)] with a hn ha
  have hn' : 0 < (N a : ℝ) := by exact_mod_cast hn
  have hb := reserve_lb c (N a)
  have hp : (0 : ℝ) < reserveSlots c (N a) := lt_of_lt_of_le (by positivity) hb
  have hj : ((k * Δ a : ℕ) : ℝ) ≤ c * N a / 2 := by
    rw [Nat.cast_mul]
    rw [← mul_div_assoc, div_lt_iff₀ hn'] at ha
    linarith
  exact ⟨by exact_mod_cast hp, hb, fun _ hm ↦ reserve_fits hj hm⟩

theorem exposureRate_tendsto (k : ℕ) (hc : 0 < c)
    (hN : Tendsto N F atTop)
    (hd : Tendsto (fun a ↦ (Δ a : ℝ) / N a) F (𝓝 0))
    {L : α → ℕ} (hL : ∀ᶠ a in F, c * N a / 2 ≤ (L a : ℝ)) :
    Tendsto (fun a ↦ exposureRate k (Δ a) (L a)) F (𝓝 0) := by
  let C := 2 * (k : ℝ)^k * (k : ℝ)^2 / c
  have hC : Tendsto (fun _ : α ↦ C) F (𝓝 C) := tendsto_const_nhds
  have h : Tendsto (fun a ↦ C * ((Δ a : ℝ) / N a)) F (𝓝 0) := by
    simpa only [mul_zero] using hC.mul hd
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall (fun _ ↦ hb.trans_le (exposureRate_nonneg _ _ _))
  · intro b hb
    filter_upwards [hL, hN.eventually (eventually_gt_atTop (0 : ℕ)),
      (tendsto_order.1 h).2 b hb] with a ha hn hu
    exact (exposureRate_le hc k (Δ a) hn ha).trans_lt hu

theorem exposureExcess_tendsto (k : ℕ) {r : α → ℝ} (hr : Tendsto r F (𝓝 0)) :
    Tendsto (fun a ↦ exposureExcess k (r a)) F (𝓝 0) := by
  have h₁ : Tendsto (fun _ : α ↦ (1 : ℝ)) F (𝓝 1) := tendsto_const_nhds
  have hk : Tendsto (fun _ : α ↦ (k : ℝ)) F (𝓝 (k : ℝ)) := tendsto_const_nhds
  have he : (fun a ↦ exposureExcess k (r a)) =
      (fun a ↦ (k : ℝ) * r a) / (fun a ↦ (1 : ℝ) - r a) := by
    funext a
    rfl
  rw [he]
  simpa using (hk.mul hr).div (h₁.sub hr) (by norm_num)

/-- The error and threshold are uniform in the graph and its labelling. -/
theorem multipartite_uniform (I : Type) [Fintype I] [LinearOrder I] [Nonempty I]
    (hc : 0 < c) (hN : Tendsto N F atTop)
    (hd : Tendsto (fun a ↦ (Δ a : ℝ) / N a) F (𝓝 0)) :
    ∃ ε : α → ℝ, Tendsto ε F (𝓝 0) ∧
      ∀ᶠ a in F, 0 ≤ ε a ∧
        ∀ {V : Type} [Fintype V] [DecidableEq V] {m : I → ℕ}
          (e : (Σ i, Fin (m i)) ≃ V) {G : SimpleGraph V},
          Missing G (fun i j ↦ e ⟨i,j⟩) (Δ a) →
          (∀ i, c * N a ≤ (m i : ℝ)) →
          gridVolume G ≤ (∏ i, ((m i).factorial : ℝ)) *
            (1 + ε a) / (Fintype.card V).factorial := by
  let k := Fintype.card I
  let r (a : α) := exposureRate k (Δ a) (reserveSlots c (N a))
  have hr : Tendsto r F (𝓝 0) :=
    exposureRate_tendsto k hc hN hd (L := fun a ↦ reserveSlots c (N a))
      (Eventually.of_forall (fun a ↦ reserve_lb c (N a)))
  refine ⟨fun a ↦ exposureExcess k (r a), exposureExcess_tendsto k hr, ?_⟩
  filter_upwards [eventually_reserve k hc hN hd,
    (tendsto_order.1 hr).2 1 zero_lt_one] with a hb ha
  have hp : 0 ≤ r a := exposureRate_nonneg _ _ _
  refine ⟨div_nonneg (mul_nonneg (by positivity) hp) (sub_pos.mpr ha).le, ?_⟩
  intro V _ _ m e G miss size
  exact multipartite_bound e miss
    (fun i ↦ hb.2.2 (m i) (size i)) hb.1 le_rfl (ρ := r a) rfl ha

variable {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]

/-- Asymptotic (3) for an arbitrary indexed family, with changing part
sizes and no constraint on edges inside individual parts. -/
theorem multipartite_asymptotic
    {V : α → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {m : α → I → ℕ} (e : ∀ a, (Σ i, Fin (m a i)) ≃ V a)
    {G : ∀ a, SimpleGraph (V a)}
    (hc : 0 < c) (hN : Tendsto N F atTop)
    (hd : Tendsto (fun a ↦ (Δ a : ℝ) / N a) F (𝓝 0))
    (miss : ∀ᶠ a in F, Missing (G a) (fun i j ↦ e a ⟨i,j⟩) (Δ a))
    (size : ∀ᶠ a in F, ∀ i, c * N a ≤ (m a i : ℝ)) :
    ∃ ε : α → ℝ, Tendsto ε F (𝓝 0) ∧
      ∀ᶠ a in F, 0 ≤ ε a ∧
        gridVolume (G a) ≤ (∏ i, ((m a i).factorial : ℝ)) *
          (1 + ε a) / (Fintype.card (V a)).factorial := by
  obtain ⟨ε,hε,hev⟩ := multipartite_uniform I hc hN hd
  refine ⟨ε,hε,?_⟩
  filter_upwards [hev,miss,size] with a h hm hs
  exact ⟨h.1,h.2 (e a) hm hs⟩

#print axioms eventually_reserve
#print axioms exposureRate_tendsto
#print axioms exposureExcess_tendsto
#print axioms multipartite_uniform
#print axioms multipartite_asymptotic
end
end KiwiLean.P6b.Chamber
