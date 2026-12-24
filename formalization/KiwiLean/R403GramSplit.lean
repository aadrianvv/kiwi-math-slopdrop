import KiwiLean.R403GramClosure
import KiwiLean.R403PacketTrace

/-!
# R403 Part II §3: the orthogonal-cross-term form of the Cotlar estimate

Separated positive and negative spectra make the two cross Gram matrices
orthogonal. This single consequence suffices, without resolving the
spectrum of the diagonal Gram or choosing a side for its zero mode.
-/

open Filter MeasureTheory SchwartzMap FourierTransform Set Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

local notation "adj" => ContinuousLinearMap.adjoint

namespace ColumnSystem

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H}

omit [CompleteSpace H] in
private lemma cross_norm {Y G K : H} (h : RCLike.re ⟪G,K⟫ = 0) :
    ‖Y‖ ^ 2 ≤ ‖Y + G‖ ^ 2 + ‖Y + K‖ ^ 2 := by
  have hh := sq_nonneg ‖Y + (G + K)‖
  simp only [norm_add_sq (𝕜 := ℂ), inner_add_right, map_add, h] at hh ⊢
  linarith

namespace Row

variable {ι : Type*} [Fintype ι] (p q : C.Row ι)

def plus (h : C.Additive) : C.Row ι where
  A i := p.A i + q.A i
  a := p.a + q.a
  pair i := h (p.pair i) (q.pair i)

/-- The only use of spectral separation is the cross orthogonality h. -/
theorem cotlar (s : C.Seeds) (add : C.Additive)
    (h : RCLike.re ⟪q.gram p, p.gram q⟫ = 0) :
    p.cost ≤ 2 * (p.plus q add).cost := by
  let r := p.plus q add
  have he : r.gram p = p.gram p + q.gram p := by
    ext z
    change adj (p.A z.1 + q.A z.1) (p.a z.2) = _
    rw [map_add, add_apply]
    rfl
  have hf : p.gram r = p.gram p + p.gram q := by
    ext z
    change adj (p.A z.1) (p.a z.2 + q.a z.2) = _
    rw [map_add]
    rfl
  have hh := cross_norm (Y := p.gram p) h
  rw [← he, ← hf, ← p.cost_sq] at hh
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (r.mixed p s) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (p.mixed r s) 2
  have hm := hh.trans (add_le_add h₁ h₂)
  rw [mul_comm p.cost r.cost, mul_pow, ← add_mul] at hm
  rcases p.cost_nonneg.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact mul_nonneg (by norm_num) r.cost_nonneg
  have ha : p.cost ^ 2 ≤ r.cost ^ 2 + r.cost ^ 2 := by
    rw [sq (p.cost ^ 2)] at hm
    exact le_of_mul_le_mul_right hm (sq_pos_of_pos h₀)
  change p.cost ≤ 2 * r.cost
  nlinarith only [ha, r.cost_nonneg, sq_nonneg r.cost]

end Row

/-- Smooth one-sided filters need not be uniformly bounded separately
in cost. It is enough to bound their sum, with separated cross terms. -/
theorem propagates_of_splits (s : C.Seeds) (add : C.Additive)
    {U : H →L[ℂ] H} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ {ι : Type} [Fintype ι] (r : C.Row ι),
      ∃ p q : ℕ → C.Row ι,
        (∀ n, RCLike.re ⟪(q n).gram (p n), (p n).gram (q n)⟫ = 0) ∧
        (∀ n, ((p n).plus (q n) add).cost ≤ d * r.cost) ∧
        (∀ i, Tendsto (fun n ↦ (p n).a i) atTop (𝓝 (U (r.a i))))) :
    C.Propagates U (2 * d) := by
  refine ⟨mul_nonneg (by norm_num) hd, fun r ↦ ?_⟩
  obtain ⟨p,q,ho,hq,hl⟩ := h r
  apply isClosed_closure.mem_of_tendsto
    (f := fun n ↦ (p n).a) (tendsto_pi_nhds.mpr hl)
  refine Eventually.of_forall fun n ↦ subset_closure ⟨p n,rfl,?_⟩
  rw [mul_assoc]
  exact ((p n).cotlar (q n) s add (ho n)).trans (mul_le_mul_of_nonneg_left (hq n) (by norm_num))

#print axioms Row.cotlar
#print axioms propagates_of_splits
end ColumnSystem

namespace Trace.PacketSystem

variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : PacketSystem L F H)

lemma additive : W.system.Additive := by
  intro A B a b h k
  change W.Pair A a at h
  change W.Pair B b at k
  change W.Pair (A+B) (a+b)
  refine ⟨⟨?_,?_,?_,?_⟩, ?_⟩
  · intro Z Y φ hz hy f
    rw [add_apply, add_apply, map_add, h.scalar hz hy, k.scalar hz hy]
  · intro Z Y φ hz hy g
    rw [map_add, add_apply, add_apply, map_add, h.scalarAdj hz hy, k.scalarAdj hz hy]
  · intro i f
    rw [add_apply, add_apply, map_add, h.twist, k.twist]
  · intro i g
    rw [map_add, add_apply, add_apply, FourierTransform.fourier_add, FourierTransform.fourier_add, map_add, h.twistAdj, k.twistAdj]
  · intro φ
    rw [add_apply]
    filter_upwards [Lp.coeFn_add (A (𝓕⁻ (packet φ W.v))) (B (𝓕⁻ (packet φ W.v))),
      h.column φ, k.column φ, Lp.coeFn_add a b] with x h₁ h₂ h₃ h₄
    simp only [h₁,h₂,h₃,h₄,Pi.add_apply,smul_add]

#print axioms additive
end Trace.PacketSystem
end KiwiLean.R403
