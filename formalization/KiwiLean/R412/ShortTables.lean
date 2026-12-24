import KiwiLean.R412.ClockRouteBits
import KiwiLean.R412.ShortDirection
import KiwiLean.R412.RationalTables
import KiwiLean.R412.ClockScaleBits

/-!
# R412: the arithmetic interface of the static table solver

The encoding bounds below concern the *input*, not the profiles or
masks. They give a uniform bound after recomputing all of these
derived data from any LP point having a prescribed bit size.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
namespace KiwiLean.R412.Bump.Exact.Tables
open Adaptive
open Adaptive.Short

variable {X I L E : Type*} {N m M b r k w : ℕ} {n : E → ℕ} {T : Tables X I L E N m n}
    {y : Point m}

structure StaticBits (T : Tables X I L E N m n) (b r k : ℕ) : Prop where
  cover : ∀ x, x ∈ T.vertices
  K : Short b T.K
  param : Short b T.b
  scale : ∀ h ≤ N, Short b (T.scale h)
  mass : ∀ i ∈ T.labels.labels, Short b (T.labels.mass i)
  norm : ∀ e, Short b (T.norm e)
  sites : ∀ e, n e ≤ r
  parts : ∀ x y, ∀ p ∈ T.board.routes x y, (T.board.parts x y p).n ≤ k

def peakBits (M b w l r : ℕ) :=
  diffBits (Strip.coordBits (Kit.radixBits M (b+w)) l r)

def kitBits (M b w l r k : ℕ) :=
  b+w + 2*(totalBits (peakBits M b w l r) k+b)

theorem StaticBits.thresholds (H : T.StaticBits b r k) (M w : ℕ) :
    let a := Kit.radixBits M (b+w)
    let L := T.lambda M
    Short a L ∧ Short a (L/(10*T.b)/10) ∧ Short a (1000*L/10) ∧
    Short a (100*T.K/(L/(10*T.b))) ∧ Short a (100*T.K/(1000*L)) := by
  have hc : Short 17 100000 := by norm_num [Short]
  have h₁ : Short 4 10 := by norm_num [Short]
  have h₂ : Short 7 100 := by norm_num [Short]
  have h₃ : Short 10 1000 := by norm_num [Short]
  have hl := (Kit.alpha_bits M).divide (hc.times H.param)
  have he := hl.divide (h₁.times H.param)
  have hf := h₃.times hl
  refine ⟨hl.mono ?_,(he.divide h₁).mono ?_,(hf.divide h₁).mono ?_,
    ((h₂.times H.K).divide he).mono ?_,((h₂.times H.K).divide hf).mono ?_⟩ <;>
    unfold Kit.radixBits <;> omega

variable [DecidableEq X]

theorem StaticBits.normalized_short (H : T.StaticBits b r k) (hy : ∀ i, Short w (y i))
    (M : ℕ) (j : Fin (N+1)) (e : E) (x z : X) :
    Short (peakBits M b w T.labels.labels.card r) (T.normalized M y j e x z) := by
  have he := H.thresholds M w
  have hb : b ≤ Kit.radixBits M (b+w) := (Nat.le_add_right ..).trans Kit.radix_ge
  have hw : w ≤ Kit.radixBits M (b+w) := (Nat.le_add_left ..).trans Kit.radix_ge
  exact Strip.eta_short (Q := T.strip y j e) (B := T.labels.onEdge (T.support e))
    (K := T.K) (fun _ _ => (hy _).mono hw) ((H.scale j (Nat.le_of_lt_succ j.isLt)).mono hb)
    he.2.1 he.2.2.1 ((H.norm e).mono hb) (H.sites e) x z

theorem StaticBits.profile_short (H : T.StaticBits b r k) (hy : ∀ i, Short w (y i))
    (M h : ℕ) (x z : X) :
    Short (kitBits M b w T.labels.labels.card r k) (T.profile M y h x z) := by
  rw [profile]
  split
  · exact (Board.profile_short (H.normalized_short hy M _) H.param x z (H.parts x z)).mono
      (Nat.le_add_left ..)
  exact Short.zero

variable [Fintype X]

theorem StaticBits.kit_input (H : T.StaticBits b r k) (hy : ∀ i, Short w (y i))
    (M : ℕ) : (T.kit M y).InputBits (kitBits M b w T.labels.labels.card r k) := by
  have hb : b ≤ kitBits M b w T.labels.labels.card r k :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hw : w ≤ kitBits M b w T.labels.labels.card r k :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  exact ⟨H.cover,fun i => (hy i).mono hw,H.K.mono hb,H.param.mono hb,
    fun j hj => (H.scale j hj).mono hb,fun j _ => H.profile_short hy M j,
    fun i hi => (H.mass i hi).mono hb⟩

#print axioms StaticBits.thresholds
#print axioms StaticBits.kit_input
end KiwiLean.R412.Bump.Exact.Tables
