import KiwiLean.R404.ShortcutPackingSurgery
import Mathlib.Data.Nat.Find

/-! R404 SHORTCUTS §3: a sufficiently wide old detour, at small
mesh, supplies three disjoint strictly interior wide intervals.
This discharges the interior-packet input of the exact surgery. -/

noncomputable section

open Set Function
open scoped Classical

namespace KiwiLean.R404

private theorem first_distance_hit {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) {i j : ℕ} (hij : i ≤ j) {a d : ℝ} (hd : 0 < d)
    (hStep : ∀ k, i ≤ k → k < j → dist (p k) (p (k+1)) ≤ a)
    (hFar : d ≤ dist (p i) (p j)) :
    ∃ k, i < k ∧ k ≤ j ∧ d ≤ dist (p i) (p k) ∧ dist (p i) (p k) ≤ d+a ∧
      ∀ m, i ≤ m → m < k → dist (p i) (p m) < d := by
  let P (k : ℕ) := i ≤ k ∧ k ≤ j ∧ d ≤ dist (p i) (p k)
  have hP : ∃ k, P k := ⟨j,hij,le_rfl,hFar⟩
  let k := Nat.find hP
  obtain ⟨hi,hj,hk⟩ := Nat.find_spec hP
  have hki : i < k := by
    by_contra! h
    have H : k = i := le_antisymm h hi
    change d ≤ dist (p i) (p k) at hk
    rw [H,dist_self] at hk
    linarith only [hk,hd]
  have hMin (m : ℕ) (hm : i ≤ m) (hmk : m < k) : dist (p i) (p m) < d := by
    refine lt_of_not_ge fun H => Nat.find_min hP hmk ⟨hm,hmk.le.trans hj,H⟩
  have hPrev := hMin (k-1) (by omega) (by omega)
  have hNext := hStep (k-1) (by omega) (by omega)
  rw [show k-1+1=k by omega] at hNext
  have H := dist_triangle (p i) (p (k-1)) (p k)
  exact ⟨k,hki,hj,hk,by linarith only [hPrev,hNext,H],hMin⟩

/-- A direct threshold proof: use the first hits of a, 3a, …, 11a
from an interior starting vertex. Overshoots are at most a, so
alternate first hits give three disjoint ordered packets. -/
theorem exists_three_interior_packets_of_large_diameter {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) {L M R i j : ℕ} {a : ℝ} (ha : 0 < a)
    (hi : L ≤ i) (hij : i ≤ j) (hj : j < L+M)
    (hStep : ∀ k, i ≤ k → k < j → dist (p k) (p (k+1)) ≤ a)
    (hFar : 12*a ≤ dist (p i) (p j)) :
    ∃ P₀ P₁ P₂ : Packet, ValidPacket p (L+M+R) a P₀ ∧ ValidPacket p (L+M+R) a P₁ ∧
      ValidPacket p (L+M+R) a P₂ ∧ L ≤ P₀.1 ∧ P₂.2 < L+M ∧ P₀.2 < P₁.1 ∧ P₁.2 < P₂.1 := by
  let d (k : Fin 6) := (2*(k.val : ℝ)+1)*a
  have h (k : Fin 6) : ∃ u, i < u ∧ u ≤ j ∧ d k ≤ dist (p i) (p u) ∧ dist (p i) (p u) ≤ d k+a ∧
      ∀ m, i ≤ m → m < u → dist (p i) (p m) < d k := by
    have H : (k.val : ℝ) ≤ 5 := by exact_mod_cast (show k.val ≤ 5 from Nat.le_of_lt_succ k.isLt)
    exact first_distance_hit p hij (by dsimp only [d]; positivity) hStep
      (show d k ≤ dist (p i) (p j) by
        dsimp only [d]
        nlinarith only [mul_le_mul_of_nonneg_right H ha.le,hFar,ha])
  choose u hU₀ hU₁ hU₂ hU₃ hU₄ using h
  have hm : StrictMono u := by
    intro k l hkl
    have hkl' : (k.val : ℝ)+1 ≤ (l.val : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (show k.val < l.val from hkl))
    have hed : d k+a < d l := by
      dsimp only [d]
      nlinarith only [mul_le_mul_of_nonneg_right hkl' ha.le,ha]
    by_contra! hn
    by_cases he : u l = u k
    · have h₁ := hU₂ l
      rw [he] at h₁
      linarith only [h₁,hU₃ k,hed]
    · have h₁ := hU₄ k (u l) (hU₀ l).le (lt_of_le_of_ne hn he)
      linarith only [h₁,hU₂ l,hed,ha]
  have hValid {k l : Fin 6} (hkl : k < l) (hd : d k+2*a ≤ d l) :
      ValidPacket p (L+M+R) a (u k,u l) := by
    refine ⟨hm hkl,by have H := hU₁ l; omega,?_⟩
    have H := dist_triangle (p i) (p (u k)) (p (u l))
    change a ≤ dist (p (u k)) (p (u l))
    linarith only [H,hU₂ l,hU₃ k,hd]
  refine ⟨(u 0,u 1),(u 2,u 3),(u 4,u 5),hValid (by decide) ?_,hValid (by decide) ?_,hValid (by decide) ?_,
    hi.trans (hU₀ 0).le,(hU₁ 5).trans_lt hj,hm (show (1 : Fin 6) < 2 by decide),hm (show (3 : Fin 6) < 4 by decide)⟩ <;>
    norm_num [d] <;> linarith only

theorem exists_larger_old_packing_of_diameter_shortcut {X : Type*} [PseudoMetricSpace X]
    (old new : ℕ → X) {L S M R i j : ℕ} {a : ℝ} (ha : 0 < a)
    (hLeft : ∀ i < L, new i = old i)
    (hRight : ∀ i < R, new (L+S+i) = old (L+M+i))
    (hShort : ∀ i j, L ≤ i → i < L+S → L ≤ j → j < L+S → dist (new i) (new j) < a)
    (hi : L ≤ i) (hij : i ≤ j) (hj : j < L+M)
    (hStep : ∀ k, i ≤ k → k < j → dist (old k) (old (k+1)) ≤ a)
    (hFar : 12*a ≤ dist (old i) (old j))
    (Q : Finset Packet) (hQ : ValidPacking new (L+S+R) a Q) :
    ∃ Q' : Finset Packet, Q.card < Q'.card ∧ ValidPacking old (L+M+R) a Q' := by
  obtain ⟨P₀,P₁,P₂,h₀,h₁,h₂,hP₀,hP₂,h01,h12⟩ :=
    exists_three_interior_packets_of_large_diameter (R := R) old ha hi hij hj hStep hFar
  exact exists_larger_old_packing_of_shortcut old new hLeft hRight hShort
    P₀ P₁ P₂ h₀ h₁ h₂ hP₀ hP₂ h01 h12 Q hQ

#print axioms exists_three_interior_packets_of_large_diameter
#print axioms exists_larger_old_packing_of_diameter_shortcut

end KiwiLean.R404
