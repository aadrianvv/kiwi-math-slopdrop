import KiwiLean.R552.EditBound

/-!
# Minimum-edit partitions and uniform weighted decay

Optimizing over all vertex bijections gives a literal minimizing
partition, including when W is not small. Any nonnegative sequence
of weights under which W vanishes transfers to the normalized
minimum number of wrong edges with the same weights.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Topology
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [Fintype V] (G : SimpleGraph V) {q d : ℕ}

def editCount (e : BlockVertices q d ≃ V) : ℕ :=
  ((G.comap e).edgeSet \ (blockGraph q d).edgeSet).ncard

def minimizes (e : BlockVertices q d ≃ V) : Prop :=
  ∀ f : BlockVertices q d ≃ V, editCount G e ≤ editCount G f

theorem exists_minimum (hn : Fintype.card V = 2*q*d) :
    ∃ e : BlockVertices q d ≃ V, minimizes G e := by
  classical
  let e : BlockVertices q d ≃ V := Fintype.equivOfCardEq (by
    simp only [BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,hn]
    ring)
  obtain ⟨f,_,hf⟩ := exists_min_image univ (editCount G) ⟨e,mem_univ _⟩
  exact ⟨f,fun g => hf _ (mem_univ g)⟩

def optimum (hn : Fintype.card V = 2*q*d) : BlockVertices q d ≃ V :=
  (exists_minimum G hn).choose

theorem optimum_min (hn : Fintype.card V = 2*q*d) : minimizes G (optimum G hn) :=
  (exists_minimum G hn).choose_spec

omit [Fintype V] in
lemma stable_after_reindex {e : BlockVertices q d ≃ V} (he : minimizes G e) :
    minimizes (G.comap e) (Equiv.refl _) := by
  intro f
  exact he (f.trans e)

variable [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma regular_reindex (hr : G.IsRegularOfDegree d) (e : BlockVertices q d ≃ V)
    [DecidableRel (G.comap e).Adj] : (G.comap e).IsRegularOfDegree d := by
  intro v
  exact ((SimpleGraph.Iso.comap e G).degree_eq v).symm.trans (hr.degree_eq _)

theorem minimum_near (hn : Fintype.card V = 2*q*d) (h : Small G d) :
    ((editCount G (optimum G hn)):ℝ) / (d:ℝ)^2 ≤ 4024 * errorRatio G d := by
  obtain ⟨e,he⟩ := h.near_block hn
  rw [div_le_iff₀ (pow_pos h.pos _)]
  exact (Nat.cast_le.mpr (optimum_min G hn e)).trans he

variable {W : ℕ → Type*} [∀ n, DecidableEq (W n)] [∀ n, Fintype (W n)]
    {b k : ℕ → ℕ} (H : ∀ n, SimpleGraph (W n)) [∀ n, DecidableRel (H n).Adj]
    (hord : ∀ n, Fintype.card (W n) = 2*b n*k n)

theorem weighted_edits {w : ℕ → ℝ} (hw : ∀ᶠ n in atTop, 0 ≤ w n)
    (hd : ∀ᶠ n in atTop, 0 < k n) (hr : ∀ᶠ n in atTop, (H n).IsRegularOfDegree (k n))
    (he : Tendsto (fun n => errorRatio (H n) (k n)) atTop (𝓝 0))
    (hs : Tendsto (fun n => w n * errorRatio (H n) (k n)) atTop (𝓝 0)) :
    Tendsto (fun n => w n * ((editCount (H n) (optimum (H n) (hord n)):ℝ) / (k n : ℝ)^2))
      atTop (𝓝 0) := by
  have hh : Tendsto (fun n => 4024 * (w n * errorRatio (H n) (k n))) atTop (𝓝 0) := by
    simpa using hs.const_mul (4024:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (hw.mono fun n h => mul_nonneg h (by positivity)) ?_
  filter_upwards [hd,hr,hw,he.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 / 100000 by norm_num))] with n hn hrn hwn hen
  have h : Small (H n) (k n) := ⟨hrn,by exact_mod_cast hn,by linarith⟩
  rw [mul_left_comm (4024:ℝ)]
  exact mul_le_mul_of_nonneg_left (minimum_near (H n) (hord n) h) hwn

theorem subquadratic_edits (hd : Tendsto k atTop atTop)
    (hr : ∀ᶠ n in atTop, (H n).IsRegularOfDegree (k n))
    (he : Tendsto (fun n => errorRatio (H n) (k n)) atTop (𝓝 0)) :
    Tendsto (fun n => (editCount (H n) (optimum (H n) (hord n)):ℝ) / (k n : ℝ)^2)
      atTop (𝓝 0) := by
  simpa only [one_mul] using weighted_edits H hord (w := fun _ => 1)
    (Eventually.of_forall fun _ => zero_le_one) (hd.eventually (eventually_gt_atTop 0)) hr he
    (by simpa only [one_mul])

#print axioms weighted_edits
#print axioms subquadratic_edits
end KiwiLean.R552.Rounding
