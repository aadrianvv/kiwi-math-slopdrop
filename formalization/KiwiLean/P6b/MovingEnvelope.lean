import KiwiLean.P6b.DensitySaturation
import KiwiLean.P6b.DeletionProfile

/-! P6b §4: the sequential sharp graph theorem implies a uniform bound
over all graphs below the moving cap, with no density-away case. -/
namespace KiwiLean.P6b.Extremes
open KiwiLean.P6a KiwiLean.P6b.Deletion Filter Topology
open scoped Classical
noncomputable section

def movingB (t : ℕ) (H : ℝ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  normalizer (prefactor t) H ((t : ℝ)/2) n (cap p n)

/-- Hypothesis (1), stated with arbitrary orders tending to infinity. -/
def SharpAt (t : ℕ) (H : ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ (V : ℕ → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj],
    Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) atTop atTop →
    Tendsto (fun i ↦ density (G i)) atTop (𝓝 p) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, gridVolume (G i) ≤ (1+ε) * graphB t H (G i)

variable {p ε : ℝ} {t : ℕ} {H : ℝ → ℝ}

theorem cap_tendsto_aux (p : ℝ) {N : ℕ → ℕ}
    (hn : Tendsto (fun i ↦ (N i : ℝ)) atTop atTop) :
    Tendsto (fun i ↦ cap p (N i)) atTop (𝓝 p) := by
  simpa only [cap,add_zero] using (hn.const_div_atTop (1-p)).const_add p

theorem cap_tendsto (p : ℝ) : Tendsto (cap p) atTop (𝓝 p) :=
  cap_tendsto_aux p (N := id) tendsto_natCast_atTop_atTop

theorem cap_le_one (hp : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    cap p n ≤ 1 := by
  have hn' : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h : (1-p)/(n : ℝ) ≤ 1-p :=
    (div_le_iff₀ (by positivity)).mpr
      (by simpa using mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr hp))
  unfold cap
  linarith

theorem branch_range (ht : 1 ≤ t) (hl : 1/((t : ℝ)+1) < p)
    (hu : p < 1/(t : ℝ)) : 0 < p ∧ p < 1 :=
  ⟨lt_trans (by positivity) hl,
    hu.trans_le ((div_le_one (by positivity)).mpr (Nat.one_le_cast.mpr ht))⟩

theorem movingB_pos (H : ℝ → ℝ) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    ∀ᶠ n in atTop, 0 < movingB t H p n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), (cap_tendsto p).eventually_const_lt hl,
    (cap_tendsto p).eventually_lt_const hu] with n hn h₁ h₂
  exact mul_pos (mul_pos (prefactor_pos ht h₁ h₂)
    (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _)

private theorem compare_normalizers (h : Scalar.Profile H) {x y : ℝ} {n : ℕ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) (he : 0 < ε)
    (hc : (1+ε/2)*prefactor t x ≤ (1+ε)*prefactor t y) :
    (1+ε/2)*normalizer (prefactor t) H ((t : ℝ)/2) n x ≤
      (1+ε)*normalizer (prefactor t) H ((t : ℝ)/2) n y := by
  have hm := h.anti ⟨hx,hxy.trans hy⟩ ⟨hx.trans_le hxy,hy⟩ hxy
  have hd : Real.exp (-(n : ℝ)*H x) ≤ Real.exp (-(n : ℝ)*H y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by simp))
  have hp : 0 ≤ prefactor t y := by unfold prefactor; positivity
  calc
    _ = ((1+ε/2)*prefactor t x) * (n : ℝ)^((t : ℝ)/2) * Real.exp (-(n : ℝ)*H x) := by
      unfold normalizer
      ring
    _ ≤ ((1+ε)*prefactor t y) * (n : ℝ)^((t : ℝ)/2) * Real.exp (-(n : ℝ)*H y) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity)) hd
        (by positivity) (by positivity)
    _ = _ := by unfold normalizer; ring

/-- Replace a feasible graph by a subgraph within 2/n² of the cap. -/
theorem sharp_along (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hs : SharpAt t H p)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i, SimpleGraph (V i))
    (hn : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ)) atTop atTop)
    (hg : ∀ i, prob (G i) ≤ cap p (Fintype.card (V i))) (he : 0 < ε) :
    ∀ᶠ i in atTop, gridVolume (G i) ≤ (1+ε)*movingB t H p (Fintype.card (V i)) := by
  obtain ⟨hp,hp'⟩ := branch_range ht hl hu
  let N (i : ℕ) := Fintype.card (V i)
  have hc (i : ℕ) : cap p (N i) ≤ 1 := cap_le_one hp'.le Fintype.card_pos
  choose K hK using fun i ↦ saturate (G i) (hg i) (hc i)
  have hy : Tendsto (fun i ↦ cap p (N i)) atTop (𝓝 p) := cap_tendsto_aux p hn
  have hstep : Tendsto (fun i ↦ (2:ℝ)/(N i : ℝ)^2) atTop (𝓝 0) := by
    have heq : (fun i ↦ (2:ℝ)/(N i : ℝ)^2) = (fun i ↦ (2:ℝ)/N i/N i) := by
      funext i
      ring
    rw [heq]
    exact (hn.const_div_atTop (2:ℝ)).div_atTop hn
  have hx : Tendsto (fun i ↦ prob (K i)) atTop (𝓝 p) := by
    have hlow := hy.sub hstep
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hy
      (fun i ↦ (hK i).2.2) (fun i ↦ (hK i).2.1)
  have hd : Tendsto (fun i ↦ density (K i)) atTop (𝓝 p) := by
    simpa only [prob_eq] using hx
  have hk := hs V K hn hd (ε/2) (by positivity)
  have h₁ := ((prefactor_continuous t).tendsto p).comp hx
  have h₂ := ((prefactor_continuous t).tendsto p).comp hy
  have hgap := (h₂.const_mul (1+ε)).sub (h₁.const_mul (1+ε/2))
  have hpos : 0 < (1+ε)*prefactor t p - (1+ε/2)*prefactor t p := by
    nlinarith only [mul_pos he (prefactor_pos ht hl hu)]
  filter_upwards [hk,hx.eventually_const_lt hp,hgap.eventually_const_lt hpos]
    with i hi hxi hgi
  refine (volume_anti (hK i).1).trans (hi.trans ?_)
  rw [graphB,← prob_eq,movingB]
  exact compare_normalizers h hxi (hK i).2.1 (hc i) he (sub_pos.mp hgi).le

private structure Input where
  V : Type
  fin : Fintype V
  dec : DecidableEq V
  inh : Nonempty V
  G : SimpleGraph V

attribute [local instance] Input.fin Input.dec Input.inh

/-- Uniformity in the graph and its vertex type follows by taking a
violating sequence of strictly unbounded orders. -/
theorem sharp_envelope (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hs : SharpAt t H p)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, Envelope n (cap p n) ((1+ε)*movingB t H p n) := by
  by_contra hbad
  have hex : ∀ i : ℕ, ∃ X : Input, i < Fintype.card X.V ∧
      prob X.G ≤ cap p (Fintype.card X.V) ∧
      (1+ε)*movingB t H p (Fintype.card X.V) < gridVolume X.G := by
    intro i
    by_contra! hno
    apply hbad
    filter_upwards [eventually_gt_atTop i] with n hn
    intro V fin dec inh G hcard hg
    subst n
    exact hno ⟨V,fin,dec,inh,G⟩ hn hg
  choose X hX using hex
  have hn : Tendsto (fun i ↦ Fintype.card (X i).V) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with i hi
    exact hi.trans (hX i).1.le
  have hh := sharp_along h ht hl hu hs (V := fun i ↦ (X i).V)
    (fun i ↦ (X i).G) (tendsto_natCast_atTop_atTop.comp hn)
    (fun i ↦ (hX i).2.1) he
  obtain ⟨i,hi⟩ := hh.exists
  exact (not_lt_of_ge hi) (hX i).2.2

#print axioms cap_tendsto
#print axioms movingB_pos
#print axioms sharp_along
#print axioms sharp_envelope
end
end KiwiLean.P6b.Extremes
