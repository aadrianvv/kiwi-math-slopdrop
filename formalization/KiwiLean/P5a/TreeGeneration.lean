module

public import KiwiLean.P5a.TreeGenerationPGF
public import KiwiLean.P5a.TreeLaw
import KiwiLean.P5a.GraftBasic

/-!
# Descendant counts of a truncated Galton–Watson tree

For every truncation depth at least `a`, the count at level `a` has law
`generationMass a`. The proof uses the product of probability generating
functions on the ordered forest and the geometric offspring recursion.
-/

@[expose] public section

namespace KiwiLean.P5a.Forest

open scoped ENNReal

/-- Independent roots multiply the probability generating functions of their
generation sizes. -/
theorem forestLaw_pgf (p : PMF Tree) (a n : ℕ) (z : ℝ≥0∞) :
    massSum (forestLaw p n) (fun f => z ^ (generation a f).length) =
      massSum p (fun t => z ^ (generation a [t]).length) ^ n := by
  induction n with
  | zero => simp [massSum_pure]
  | succ n ih =>
    have hadd (t : Tree) (f : List Tree) :
        z ^ (generation a (t :: f)).length =
          z ^ (generation a [t]).length * z ^ (generation a f).length := by
      rw [show t :: f = [t] ++ f from rfl, generation_append, List.length_append, pow_add]
    rw [forestLaw_succ, massSum_bind]
    rw [pow_succ', ← massSum_mul_right]
    apply congrArg (massSum p)
    funext t
    rw [massSum_map]
    rw [← ih, ← massSum_mul_left]
    apply congrArg (massSum (forestLaw p n))
    exact funext (hadd t)

/-- Geometric offspring act on generating functions by the fractional-linear
map of the critical walk. -/
theorem geometric_pgf {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    massSum geometric (fun n => ENNReal.ofReal z ^ n) = ENNReal.ofReal (offspringPGF z) := by
  apply massSum_of_hasSum geometric geometric_apply (generationMass_nonneg 1) hz
  simpa only [generationMass_one] using hasSum_offspringPGF z hz (by linarith)

theorem treeLaw_pgf (a b : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    massSum (treeLaw (a + b)) (fun t => ENNReal.ofReal z ^ (generation a [t]).length) =
      ENNReal.ofReal (generationPGF a z) := by
  have hden (n : ℕ) : 0 < 1 + n * (1 - z) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hz'))
  induction a with
  | zero =>
    simp [generation, generationPGF, massSum, ENNReal.tsum_mul_right, PMF.tsum_coe]
  | succ a ih =>
    have hp : 0 ≤ generationPGF a z :=
      (hasSum_generationPGF a z hz.le (hden a)).nonneg fun n =>
        mul_nonneg (generationMass_nonneg a n) (pow_nonneg hz.le _)
    have hp' : generationPGF a z ≤ 1 :=
      sub_le_self _ (div_nonneg (sub_nonneg.mpr hz') (hden a).le)
    have hstep : offspringPGF (generationPGF a z) = generationPGF (a+1) z := by
      rw [← iterate_offspringPGF a z (hden a), ← iterate_offspringPGF (a+1) z (hden (a+1)),
        Function.iterate_succ_apply']
    rw [Nat.succ_add, treeLaw_succ, massSum_bind]
    simp only [massSum_map, generation_cons, generation_nil, List.append_nil, forestLaw_pgf, ih]
    rw [geometric_pgf hp hp', hstep]

/-- Truncating deeper than the observed generation leaves its count law
unchanged. -/
theorem treeLaw_generation_add (a b l : ℕ) :
    (treeLaw (a + b)).toMeasure.real {t | (generation a [t]).length = l} =
      generationMass a l :=
  generation_of_massSum _ (fun t => (generation a [t]).length) a
    (fun _ hz hz' => treeLaw_pgf a b hz hz') l

theorem treeLaw_generation (a l : ℕ) :
    (treeLaw a).toMeasure.real {t | (generation a [t]).length = l} = generationMass a l :=
  treeLaw_generation_add a 0 l

end KiwiLean.P5a.Forest
