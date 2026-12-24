import KiwiLean.R412.AveragePeel
import KiwiLean.R412.StretchIntegral

/-!
# R412: the unweighted average-stretch theorem, with explicit constants

An integer-layer version of the star decomposition of Elkin, Emek,
Spielman and Teng (arXiv:cs/0411064, Theorem 3.3 and Section 4).
All edges in these expanded graphs have length one. There is no
weighted contraction step or external average-stretch premise.

Six times the ceiling base-two logarithm of 2n suffices for both
the number of recursive levels and the volume-doubling argument.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Stretch
open Perturbation Routing

universe u

namespace Cone
variable {n m v j : ℕ}

lemma level_area (n : ℕ) : 4*n^2 ≤ 2^(2*levels n) := by
  calc
    _ = (2*n)^2 := by ring
    _ ≤ (2^levels n)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul,mul_comm (levels n)]

lemma volume_depth (hn : 2 ≤ n) (hm : m ≤ n^2) (hj : j ≤ 4*m) :
    2*j+1 < 2^(6*levels n) := by
  have hp : 0 < levels n := Nat.clog_pos (by decide) (by omega)
  calc
    _ < 4*(4*n^2) := by
      have : 0 < n^2 := by positivity
      omega
    _ ≤ 4 * 2^(2*levels n) := Nat.mul_le_mul_left _ (level_area n)
    _ = 2^(2+2*levels n) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma radius_depth (hm : m ≤ n^2) (hv : v ≤ n+2*m) :
    3^(6*levels n)*v ≤ 4^(6*levels n) := by
  have hx : v ≤ 4*n^2 := by nlinarith
  calc
    _ ≤ 3^(6*levels n) * 2^(2*levels n) := Nat.mul_le_mul_left _ (hx.trans (level_area n))
    _ = (3^3 * 2)^(2*levels n) := by rw [mul_pow,← pow_mul,← mul_assoc]; rfl
    _ ≤ (4^3)^(2*levels n) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul,← mul_assoc]; rfl

lemma charge_limit {l : ℕ} (hl : 0 < l) :
    charge (6*l) (6*l) * 2 ≤ 55296*l^3 := by
  unfold charge fee
  calc
    _ ≤ (2*(6*l)) * (64*(6*l)*(6*l)) * 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

end Cone

open Cone

theorem unweighted_average {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n^2) :
    Average.{u} n m (55296 * (levels n:ℝ)^3) := by
  intro V D _ _ P E hc hv hd _
  have hl : 0 < levels n := Nat.clog_pos (by decide) (by omega)
  obtain ⟨o⟩ := hc.nonempty
  obtain ⟨Q,hQ,_,hs⟩ := solve E (by positivity) (volume_depth hn hm hd)
    le_rfl (initial hc o) (radius_depth hm hv)
  refine ⟨Q,hQ.sub,hQ.tree,?_⟩
  have he : (∑ e, Q.dist (E.src e) (E.dst e)) ≤ Fintype.card D * (55296 * (levels n)^3) := by
    calc
      _ = stretch E Q univ := by simp [stretch]
      _ ≤ _ := hs
      _ ≤ charge (6*levels n) (6*levels n) * (2 * Fintype.card D) :=
        Nat.mul_le_mul_left _ (volume_le E _)
      _ = Fintype.card D * (charge (6*levels n) (6*levels n) * 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (charge_limit hl)
  exact_mod_cast he

theorem tree_list_unconditional {X : Type u} [Fintype X] {G : SimpleGraph X}
    (hg : G.Connected) (hn : 2 ≤ Fintype.card X) :
    ∃ F : Fin (Fintype.card X^2) → SimpleGraph X,
      TreeList G F (allowance 55296 3 (Fintype.card X)) := by
  have hm : Fintype.card G.edgeSet ≤ Fintype.card X^2 := by
    rw [G.card_edgeSet]
    exact G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)
  apply integral_tree_list hg hn
  simpa only [Nat.cast_ofNat] using unweighted_average.{u} hn hm

#print axioms unweighted_average
#print axioms tree_list_unconditional
end KiwiLean.R412.Stretch
