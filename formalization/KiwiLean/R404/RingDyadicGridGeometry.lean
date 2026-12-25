import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Offsets and overlap of equal-width closed angular intervals. A single
fixed residue class has disjoint ordered interiors, at every resolution;
each child midpoint remains inside a half-step of its parent. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Finset Real
def gridMark (a h:ℝ)(j:ℕ):ℝ:=a+((j:ℝ)+1/2)*h
theorem grid_child_shift (a h:ℝ)(j:ℕ)(p:0≤h):|gridMark a h j-gridMark a (2*h) (j/2)|≤h/2:=by
  have low:2*(j/2)≤j:=by omega
  have high:j≤2*(j/2)+1:=by omega
  have l:2*((j/2:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast low
  have u:(j:ℝ)≤2*((j/2:ℕ):ℝ)+1:=by exact_mod_cast high
  dsimp only [gridMark]
  rw [abs_le]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_right l p,mul_le_mul_of_nonneg_right u p]
theorem grid_block_order {a h H:ℝ}{K i j:ℕ}(_kp:0<K)(width:2*H≤(K:ℝ)*h)(h0:0≤h)
    (ij:i<j)(color:i%K=j%K):
    ∀x∈Icc (gridMark a h i-H) (gridMark a h i+H),
    ∀y∈Icc (gridMark a h j-H) (gridMark a h j+H),x≤y:=by
  have parts₁:=Nat.mod_add_div i K
  have parts₂:=Nat.mod_add_div j K
  have ord:i/K<j/K:=by
    by_contra! no
    have mul:=Nat.mul_le_mul_left K no
    omega
  have mul:=Nat.mul_le_mul_left K (Nat.succ_le_of_lt ord)
  rw [Nat.mul_succ] at mul
  have gap:i+K≤j:=by omega
  have rg:(i:ℝ)+K≤(j:ℝ):=by exact_mod_cast gap
  intro x hx y hy
  have step:=mul_le_mul_of_nonneg_right rg h0
  dsimp only [gridMark] at hx hy
  linarith only [hx.2,hy.1,width,show (i:ℝ)*h+(K:ℝ)*h≤(j:ℝ)*h from by simpa only [add_mul] using step]
#print axioms grid_child_shift
#print axioms grid_block_order
end KiwiLean.R404.RingTransfer
