import KiwiLean.R412.PriceTable
import KiwiLean.R412.ConeDistance

/-!
# R412: the exact measured expansion of a printed candidate

Compute all source distances from the adjacency matrix and all
target distances from the integral ribbons. The score is zero
on coincident pairs and is the maximum of the rational ratios
on distinct pairs. No guessed distortion is used.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000
open Finset
namespace KiwiLean.R412.Routing.Frame
open Stretch.Cone.Run Markers

variable {V X F : Type*} [Fintype F] [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  (Z : Frame X F) (g : Adj V) (f : V → X)

def dominates := decide ((∀ x y, f x = f y → x = y) ∧
  ∀ x y, rank g y x ≤ Z.price (f x) (f y))

def slopes :=
  insert (0:ℚ) (univ.image fun p : V × V => (Z.price (f p.1) (f p.2):ℚ)/rank g p.2 p.1)

def measure := (Z.slopes g f).max' (show (Z.slopes g f).Nonempty from ⟨0,mem_insert_self ..⟩)

theorem measure_nn : 0 ≤ Z.measure g f :=
  le_max' _ _ (mem_insert_self ..)

variable {g} {G : SimpleGraph V} (hg : Represents g G) (hp : Positive Z.net)

include hg hp

theorem dominates_iff : Z.dominates g f = true ↔ Function.Injective f ∧
    ∀ x y, gd G x y ≤ distance Z.net (f x) (f y) := by
  rw [dominates,decide_eq_true_iff]
  apply and_congr
  · exact ⟨fun h _ _ => h _ _,fun h _ _ hx => h hx⟩
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [hg.dist_eq,Z.exact_price hp,gd,Nat.cast_le]

theorem measured (hc : G.Connected) (x y : V) :
    (distance Z.net (f x) (f y):ℝ) ≤ (Z.measure g f:ℝ)*gd G x y := by
  by_cases h : x = y
  · subst y
    rw [gd_self,mul_zero,Nat.eq_zero_of_le_zero ((Walk.stay (f x) (H := Z.net)).price_le),
      Nat.cast_zero]
  have hv : 0 < G.dist x y := Nat.pos_of_ne_zero (mt hc.dist_eq_zero_iff.mp h)
  have he : (Z.price (f x) (f y):ℚ)/rank g y x ≤ Z.measure g f :=
    le_max' (Z.slopes g f) _ (mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩))
  rw [hg.dist_eq,Z.exact_price hp] at he
  unfold gd
  exact_mod_cast (div_le_iff₀ (by exact_mod_cast hv : (0:ℚ) < G.dist x y)).mp he

theorem measure_le {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ x y, (distance Z.net (f x) (f y):ℝ) ≤ K*gd G x y) :
    (Z.measure g f:ℝ) ≤ K := by
  have hh : Z.measure g f ∈ Z.slopes g f := max'_mem _ _
  rcases mem_insert.mp hh with he|hi
  · rw [he,Rat.cast_zero]
    exact hk
  obtain ⟨⟨x,y⟩,_,he⟩ := mem_image.mp hi
  change (Z.price (f x) (f y):ℚ)/rank g y x = _ at he
  rw [← he,hg.dist_eq,Z.exact_price hp,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  rcases (Nat.zero_le (G.dist x y)).eq_or_lt with hz|hz
  · rw [← hz,Nat.cast_zero,div_zero]
    exact hk
  exact (div_le_iff₀ (by exact_mod_cast hz : (0:ℝ) < G.dist x y)).mpr (hu _ _)

#print axioms dominates_iff
#print axioms measured
#print axioms measure_le
end KiwiLean.R412.Routing.Frame
