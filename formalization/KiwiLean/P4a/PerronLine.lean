import KiwiLean.P4a.PerronHyp
import KiwiLean.P4a.PerronWeight
import KiwiLean.P4a.PerronClock

/-! Every member of the semigroup preserves the one-dimensional
eigenline. Contraction and the clock lemma identify all its multipliers. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T : ℝ → Op μ} {A : Op μ} {q : ℝ} {f g x : V μ}

def coeff (f g x : V μ) := ⟪g,x⟫ / ⟪g,f⟫

theorem Principal.center (e : Principal A q f g) (x : V μ) :
    ⟪g,x - coeff f g x • f⟫ = 0 := by
  rw [inner_sub_right,real_inner_smul_right,coeff,div_mul_cancel₀ _ e.cross.ne',sub_self]

theorem Principal.fixed_left (e : Principal A q f g) (x : V μ) :
    ⟪g,(q⁻¹ • A) x⟫ = ⟪g,x⟫ := by
  rw [_root_.smul_apply,real_inner_smul_right,e.left,inv_mul_cancel_left₀ e.pos.ne']

theorem Principal.unique (e : Principal A q f g) (hp : Improving A)
    (hx : A x = q • x) : x = coeff f g x • f := by
  by_contra hn
  have he := mass_strict (hp.scale (inv_pos.mpr e.pos)) e.g_pos e.fixed_left
    (e.center x) (sub_ne_zero.mpr hn)
  have he' : (q⁻¹ • A) (x - coeff f g x • f) = x - coeff f g x • f := by
    rw [_root_.smul_apply,map_sub,map_smul,hx,e.right,
      smul_comm (coeff f g x),← smul_sub,inv_smul_smul₀ e.pos.ne']
  rw [he'] at he
  exact lt_irrefl _ he

theorem Principal.nonzero (e : Principal A q f g) : f ≠ 0 := by
  intro he
  have h := e.cross
  rw [he,inner_zero_right] at h
  exact lt_irrefl _ h

theorem Flow.normalize (h : Flow T) (e : Principal (T 1) q f g) :
    ∃ θ : ℝ, 0 ≤ θ ∧ ∀ s, 0 < s → exp (θ*s) • T s f = f := by
  let m := fun s ↦ coeff f g (T s f)
  have hm (s) (hs : 0 < s) : T s f = m s • f := by
    refine e.unique (h.improve 1 zero_lt_one) ?_
    rw [← h.apply_add zero_lt_one hs,add_comm 1 s,h.apply_add hs zero_lt_one,e.right,map_smul]
  have hf : 0 ≤ f := (Lp.coeFn_nonneg _).mp (e.f_pos.mono fun _ hw ↦ hw.le)
  have hg : 0 ≤ g := (Lp.coeFn_nonneg _).mp (e.g_pos.mono fun _ hw ↦ hw.le)
  have hn : g ≠ 0 := by
    intro he
    have hc := e.cross
    rw [he,inner_zero_left] at hc
    exact lt_irrefl _ hc
  have hp (s) (hs : 0 < s) : 0 < m s := by
    refine div_pos ?_ e.cross
    rw [real_inner_comm]
    exact pair_pos (h.improve s hs f hf e.nonzero) hg hn
  have hb (s) (hs : 0 < s) : m s ≤ 1 := by
    have he := h.norm_le hs f
    rw [hm s hs,norm_smul,Real.norm_of_nonneg (hp s hs).le] at he
    exact le_of_mul_le_mul_right (he.trans_eq (one_mul _).symm) (norm_pos_iff.mpr e.nonzero)
  have hmul (s t) (hs : 0 < s) (ht : 0 < t) : m (s+t) = m s * m t := by
    have he := hm (s+t) (add_pos hs ht)
    rw [h.apply_add hs ht,hm t ht,map_smul,hm s hs,smul_smul,mul_comm (m t)] at he
    exact smul_left_injective ℝ e.nonzero he.symm
  obtain ⟨θ,hθ,he⟩ := clock hmul hp hb
  refine ⟨θ,hθ,?_⟩
  intro s hs
  rw [hm s hs,smul_smul,he s hs,one_smul]

#print axioms Principal.unique
#print axioms Flow.normalize
end
end KiwiLean.P4a.Perron
