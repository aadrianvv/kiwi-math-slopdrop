import KiwiLean.R412.RationalScales
import KiwiLean.R412.PartitionTape

/-!
# R412: materializing the data retained between clock levels

The finite table cache stores both indices and values. Every new
carrier coloring, padding index and distance table is computed once
before the next step. This avoids recursively evaluating an earlier
level's nested minima at each later table lookup.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Exact
open Shifts.Exact

variable {X Y : Type*} [DecidableEq X]

def memo (l : List X) (fallback : Y) (f : X → Y) : X → Y :=
  let a := l.map fun x => (x,f x)
  fun x => (a.lookup x).getD fallback

theorem memo_eq {l : List X} (hl : ∀ x, x ∈ l) (y : Y) (f : X → Y) : memo l y f = f := by
  have hh (i : X) (v : List X) (hi : i ∈ v) :
      (v.map fun j => (j,f j)).lookup i = some (f i) := by
    induction v with
    | nil => simp at hi
    | cons j v ih =>
      by_cases he : j = i
      · subst j
        simp
      have hij : (i == j) = false := by simp [Ne.symm he]
      simpa only [List.map_cons,List.lookup,hij] using ih ((List.mem_cons.mp hi).resolve_left (Ne.symm he))
  exact funext fun i => by simp only [memo,hh i l (hl i),Option.getD_some]

def square (l : List X) (f : X → X → ℚ) : X → X → ℚ :=
  memo l (fun _ => 0) fun x => memo l 0 (f x)

lemma square_eq {l : List X} (hl : ∀ x, x ∈ l) (f : X → X → ℚ) : square l f = f := by
  simp only [square,memo_eq hl]

structure Stage (X : Type*) (M : ℕ) where
  tower : Tower X M
  previous : X → X → ℚ

namespace Stage
variable {M : ℕ} (S : Stage X M)

def start (x : X) (hm : 0 < M) : Stage X M where
  tower := ⟨x, fun _ _ _ => x, fun _ _ => ⟨0,hm⟩⟩
  previous := fun _ _ => 0

def install (h : ℕ) (g : Fin M → X → X) (p : X → Fin M) (d : X → X → ℚ) : Stage X M where
  tower := {S.tower with color := Function.update S.tower.color (h+1) g,
                         padded := Function.update S.tower.padded (h+1) p}
  previous := d

def save (v : List X) (h : ℕ) (z : Split X M) (d : X → X → ℚ) : Stage X M :=
  let g := memo (List.finRange M) (fun _ => S.tower.fallback)
    (fun i => memo v S.tower.fallback (z.colors i))
  S.install h g (memo v (z.index S.tower.fallback) z.index) d

lemma save_eq {v : List X} (hv : ∀ x, x ∈ v) (h : ℕ) (z : Split X M) (d : X → X → ℚ) :
    S.save v h z d = S.install h z.colors z.index d := by
  simp only [save,memo_eq hv,memo_eq (fun i : Fin M => List.mem_finRange i)]

#print axioms save_eq
end Stage
end KiwiLean.R412.Bump.Exact
