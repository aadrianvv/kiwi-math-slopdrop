import KiwiLean.P6b.ProfileLimits
import KiwiLean.P6b.ExactStructure

/-! Any graph reaching either of the two extremal volume thresholds
is a contender. The arguments use only the cap and its rounding slack,
and require neither transitive orientations nor uniqueness. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes Filter
open scoped Topology Classical
noncomputable section

def Contender (p : ℝ) (g : GraphPoint) :=
  ((fPlus g.n (1-p):ℝ)/g.n.factorial ≤ g.vol ∨ 1 ≤ (fMinus g.n p:ℝ)*g.vol)

def Eligible (p : ℝ) (g : GraphPoint) :=
  g.p ≤ cap p g.n ∧ cap p g.n*(g.n:ℝ)^2 ≤ g.p*(g.n:ℝ)^2+2 ∧ Contender p g

def Stable (p : ℝ) (k : ℕ) (α : ℝ) (K : ℕ) :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → density G ≤ cap p n →
    cap p n*(n:ℝ)^2 ≤ density G*(n:ℝ)^2+2 →
    ((fPlus n (1-p):ℝ)/n.factorial ≤ gridVolume G ∨ 1 ≤ (fMinus n p:ℝ)*gridVolume G) →
    ∃ c : V → Fin k, Localized G c α K ε

variable {p α r : ℝ} {k K : ℕ} {g : ℕ → GraphPoint}

theorem stable_of_sequence (h : ∀ ε > 0, ∀ (f : ℕ → GraphPoint),
    Tendsto (fun j ↦ (f j).n) atTop atTop → (∀ j, Eligible p (f j)) →
    ∃ j, ∃ d : (f j).V → Fin k, Localized (f j).graph d α K ε) :
    Stable p k α K := by
  intro ε hε
  by_contra hb
  have hex : ∀ i : ℕ, ∃ X : GraphPoint, i < X.n ∧ Eligible p X ∧
      ¬∃ d : X.V → Fin k, Localized X.graph d α K ε := by
    intro i
    by_contra hno
    apply hb
    filter_upwards [eventually_gt_atTop i] with n hn
    intro V fin dec inh G adj hn' hu hl hv
    subst n
    by_contra hbad
    exact hno ⟨⟨V,fin,dec,inh,G,adj⟩,hn,⟨hu,hl,hv⟩,hbad⟩
  choose X hX using hex
  have hn : Tendsto (fun j ↦ (X j).n) atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [eventually_ge_atTop M] with j hj
    exact hj.trans (hX j).1.le
  obtain ⟨j,hj⟩ := h ε hε X hn fun j ↦ (hX j).2.1
  exact (hX j).2.2 hj

theorem eligible_density (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hg : ∀ j, Eligible p (g j)) : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p) := by
  let N (j) := (g j).n
  have hn' : Tendsto (fun j ↦ (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hq : Tendsto (fun j ↦ cap p (N j)) atTop (𝓝 p) := (cap_tendsto p).comp hn
  have hstep : Tendsto (fun j ↦ (2:ℝ)/(N j:ℝ)^2) atTop (𝓝 0) := by
    have heq : (fun j ↦ (2:ℝ)/(N j:ℝ)^2) = (fun j ↦ (2:ℝ)/N j/N j) := by
      funext j
      ring
    rw [heq]
    exact (hn'.const_div_atTop (2:ℝ)).div_atTop hn'
  have hh := hq.sub hstep
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh hq ?_ (fun j ↦ (hg j).1)
  intro j
  have hpos : 0 < (N j:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α := (g j).V))
  change cap p (N j) - 2/(N j:ℝ)^2 ≤ (g j).p
  rw [sub_le_comm, le_div_iff₀ (sq_pos_of_pos hpos),sub_mul]
  have hsl : cap p (N j)*(N j:ℝ)^2 ≤ (g j).p*(N j:ℝ)^2+2 := (hg j).2.1
  linarith only [hsl]

theorem contender_lower {B : ℕ → ℝ} (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hg : ∀ j, Eligible p (g j)) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hplus : Tendsto (fun n ↦ ((fPlus n (1-p):ℝ)/n.factorial)/B n) atTop (𝓝 1))
    (hminus : Tendsto (fun n ↦ (fMinus n p:ℝ)*B n) atTop (𝓝 1)) (hr : r < 1) :
    ∀ᶠ j in atTop, r < (g j).vol/B (g j).n := by
  have hr' := hminus.const_mul r
  rw [mul_one] at hr'
  filter_upwards [hn.eventually hB, hn.eventually (hplus.eventually_const_lt hr),
    hn.eventually (hr'.eventually_lt_const hr)] with j hj hp hm
  rcases (hg j).2.2 with he | he
  · exact hp.trans_le (div_le_div_of_nonneg_right he hj.le)
  · apply (lt_div_iff₀ hj).mpr
    by_contra! hbad
    apply hm.not_ge
    calc
      1 ≤ _ := he
      _ ≤ (fMinus (g j).n p:ℝ)*(r*B (g j).n) :=
        mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg _)
      _ = r*((fMinus (g j).n p:ℝ)*B (g j).n) := by ring

#print axioms stable_of_sequence
#print axioms contender_lower
end
end KiwiLean.P6b.Exact
