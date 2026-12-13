import KiwiLean.P5e.StableTile
import KiwiLean.P5e.SegmentTest

/-! A good tile forces samples from a monotone graph near all the
targets of a prescribed horizontal mesh. The vertical scale can differ
from the horizontal one. -/
namespace KiwiLean.P5e.Spatial
noncomputable section

def Realized (X : ℝ → Plane) (S : Set ℝ) (f : ℝ → ℝ)
    (a b ρ β : ℝ) (z : Plane) :=
  ∃ E : Set ℝ, MonotoneOn (fun t ↦ (X t).1) E ∧
    ∀ x ∈ S, a < x → x < b → ∃ t ∈ E, 0 ≤ t ∧ t ≤ 1 ∧
      (X t).1 = z.1 + ρ*x ∧ (X t).2 = z.2 + β*f x

namespace Tile

variable {S : Set ℝ} {f : ℝ → ℝ} {δ a b D : ℝ} {I : Tile} {n : ℕ}

theorem sample_targets (hf : Short f) (hg : ¬ I.Bad S f δ)
    (hl : I.lo ≤ a) (hu : b ≤ I.hi) (hs : a + 2*D ≤ b)
    (hn : 0 < n) (hw : 0 < D) (he : δ*I.len ≤ D/n) :
    ∃ x : ℕ → ℝ, (∀ i < n, x i < x (i+1)) ∧ ∀ i ≤ n,
      x i ∈ S ∧ a < x i ∧ x i < b ∧
      |x i-(a+i*D/n)| ≤ δ*I.len ∧
      |f (x i)-I.line f (a+i*D/n)| ≤ 2*(δ*I.len) := by
  let q := fun i : ℕ ↦ a + i*D/n
  have hn' : (0:ℝ) < n := by positivity
  have hq (i : ℕ) (hi : i ≤ n) : a ≤ q i ∧ q i + δ*I.len ≤ b := by
    have hh : (i:ℝ)*D/n ≤ D := by
      rw [div_le_iff₀ hn',mul_comm D]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hw.le
    have hd := div_le_self hw.le (show (1:ℝ) ≤ n by exact_mod_cast hn)
    unfold q
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
  have hx (i : ℕ) (hi : i ≤ n) : ∃ x ∈ S, q i < x ∧ x < q i + δ*I.len := by
    by_contra h
    exact hg (.inl ⟨q i,hl.trans (hq i hi).1,(hq i hi).2.trans hu,
      fun x hxs hxo ↦ h ⟨x,hxs,hxo⟩⟩)
  choose! x hx₁ hx₂ hx₃ using hx
  refine ⟨x,?_,?_⟩
  · intro i hi
    have heq : q (i+1) = q i + D/n := by
      unfold q
      rw [Nat.cast_succ]
      ring
    exact (hx₃ i hi.le).trans_le ((add_le_add le_rfl he).trans
      (heq.ge.trans (hx₂ (i+1) hi).le))
  intro i hi
  have ha := (hq i hi).1.trans_lt (hx₂ i hi)
  have hb := (hx₃ i hi).trans_le (hq i hi).2
  have hu' : |x i-q i| ≤ δ*I.len := by
    rw [abs_of_pos (sub_pos.mpr (hx₂ i hi))]
    linarith only [hx₃ i hi]
  have hb' : |f (x i)-I.line f (x i)| ≤ δ*I.len := le_of_not_gt fun h ↦
    hg (.inr ⟨x i,⟨hl.trans ha.le,hb.le.trans hu⟩,h⟩)
  have he' : |I.line f (x i) - I.line f (q i)| ≤ δ*I.len := by
    rw [show I.line f (x i) - I.line f (q i) = (x i-q i)*I.slope f by unfold line; ring,
      abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (I.slope_abs hf)).trans hu'
  refine ⟨hx₁ i hi,ha,hb,hu',?_⟩
  exact (abs_sub_le _ (I.line f (x i)) _).trans
    ((add_le_add hb' he').trans_eq (two_mul _).symm)

#print axioms sample_targets
end Tile
end
end KiwiLean.P5e.Spatial