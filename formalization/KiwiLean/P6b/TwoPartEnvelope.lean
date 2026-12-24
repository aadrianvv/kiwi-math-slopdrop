import KiwiLean.P6b.TwoPartViolation

/-! Uniform envelopes for both objectives on arbitrary finite vertex
types, preserving the actual poset in the reciprocal case. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

def ObjectiveBound (lower : Bool) (p : ℝ) (n : ℕ) (D : ℝ) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ), Fintype.card V = n → density G ≤ cap p n →
    Competitor lower p G x → x ≤ D

variable {p ε : ℝ} {H : ℝ → ℝ} {n : ℕ}

theorem objective_envelope (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (lower : Bool) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ObjectiveBound lower p n ((1+ε)*best lower p n*movingB 1 H p n) := by
  by_contra hb
  have hex (i : ℕ) : ∃ (g : GraphPoint) (x : ℝ), i < g.n ∧ g.p ≤ cap p g.n ∧
      Competitor lower p g.graph x ∧ (1+ε)*best lower p g.n*movingB 1 H p g.n < x := by
    by_contra hno
    apply hb
    filter_upwards [eventually_gt_atTop i] with n hn
    intro V fin dec inh G adj x hcard hcap hc
    subst n
    by_contra! hv
    exact hno ⟨⟨V,fin,dec,inh,G,adj⟩,x,hn,hcap,hc,hv⟩
  choose g x hg using hex
  have hn : Tendsto (fun j ↦ (g j).n) atTop atTop := by
    refine tendsto_atTop.2 fun N ↦ ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (hg j).1.le
  have hlo : 1/(((1:ℕ):ℝ)+1) < p := by norm_num; exact hl
  have hhi : p < 1/((1:ℕ):ℝ) := by simpa using hu
  refine no_violation h hl hu (V := fun j ↦ (g j).V) (fun j ↦ (g j).graph) hn
    (Eventually.of_forall fun j ↦ (hg j).2.1) (x := x) (lower := lower)
    (Eventually.of_forall fun j ↦ (hg j).2.2.1) hε ?_
  filter_upwards [hn.eventually (movingB_pos H (t := 1) le_rfl hlo hhi)] with j hj
  exact (lt_div_iff₀ hj).mpr (hg j).2.2.2

theorem graph_envelope (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, Envelope n (cap p n)
      ((1+ε)*Mplus p (displacementCap p) (isolateCap p) n*movingB 1 H p n) := by
  filter_upwards [objective_envelope h hl hu false hε] with n hn
  intro V _ _ _ G hcard hg
  rw [prob_eq] at hg
  exact hn V G (gridVolume G) hcard hg ⟨le_rfl,fun hbad ↦ by cases hbad⟩

theorem reciprocal_bound {D : ℝ} {c e : ℕ} (hn : 0 < n) (hb : ObjectiveBound true p n D)
    (h : Realizes n c e) (hc : (c:ℝ) ≤ p*(n.choose 2:ℝ)) : 1 ≤ (e:ℝ)*D := by
  obtain ⟨V,_,_,_,rfl,rfl,rfl⟩ := h
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  have hn' : 0 < (Fintype.card V:ℝ) := by positivity
  have hcap : density (compGraph V)ᶜ ≤ cap p (Fintype.card V) := by
    rw [compl_density,cap]
    rw [Nat.cast_choose_two] at hc
    field_simp
    linarith only [hc]
  have hh := volume_product (compGraph V)
  have he : ((Fintype.card V).factorial : ℝ) *
      ((extensions V : ℝ)/(Fintype.card V).factorial) = (extensions V : ℝ) := by
    have hf : 0 < ((Fintype.card V).factorial : ℝ) := by positivity
    field_simp
  rw [volume_extensions,he] at hh
  have hp : 0 < (extensions V:ℝ) := by
    by_contra! hz
    rw [hz.antisymm (Nat.cast_nonneg _),zero_mul] at hh
    exact zero_lt_one.not_ge hh
  have hcomp : Competitor true p (compGraph V)ᶜ (1/(extensions V:ℝ)) := by
    refine ⟨(div_le_iff₀ hp).mpr ?_,fun _ ↦ ⟨inferInstance,rfl,hc,?_⟩⟩
    · rwa [mul_comm]
    · rw [div_mul_cancel₀ _ hp.ne']
  have hu := (div_le_iff₀ hp).mp (hb V (compGraph V)ᶜ _ rfl hcap hcomp)
  rwa [mul_comm]

theorem reciprocal_envelope (h : Scalar.Profile H) (hl : 1/2 < p) (hu : p < 1)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 ≤ (fMinus n p:ℝ) *
      ((1+ε)*Mminus p (displacementCap p) (isolateCap p) n*movingB 1 H p n) := by
  have hp : 0 < p := lt_trans (by norm_num) hl
  filter_upwards [objective_envelope h hl hu true hε,eventually_gt_atTop (0:ℕ),
    attain h hp hu zero_lt_one] with n hb hn ha
  obtain ⟨c,e,hR,hc,_⟩ := ha.2
  have hmin : ∃ d, Realizes n d (fMinus n p) ∧ (d:ℝ) ≤ p*(n.choose 2:ℝ) :=
    Nat.sInf_mem (s := {e | ∃ d, Realizes n d e ∧ (d:ℝ) ≤ p*(n.choose 2:ℝ)})
      ⟨e,c,hR,hc⟩
  obtain ⟨d,hR',hd⟩ := hmin
  exact reciprocal_bound hn hb hR' hd

#print axioms objective_envelope
#print axioms graph_envelope
#print axioms reciprocal_bound
#print axioms reciprocal_envelope
end
end KiwiLean.P6b.TwoPart
