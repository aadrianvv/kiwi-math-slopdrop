import KiwiLean.R412.BellmanTable
import KiwiLean.R412.WitnessPaths

/-!
# R412: labels and actual probes for the adaptive path tests

A probe specifies its initial vertex, level and prefix of centres,
using the final centre entry as its endpoint. The coordinate map
specifies where the base and collapsed variables are stored in the
LP. At rational iterates the paths are computed by Bellman tables.
At the real witness they verify (L6) by the radial argument.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Adaptive

structure Coordinates (V : Type*) (m : ℕ) where
  base : ℕ → V → V → Fin m
  extra : ℕ → ℕ → V → V → V → Fin m

structure Probe (V : Type*) (N : ℕ) where
  level : Fin (N+1)
  start : V
  centres : ℕ → V

variable {V X : Type*} [PseudoMetricSpace X] {m N : ℕ}

namespace Coordinates

variable (d : Coordinates V m) (q : Probe V N)

def targetIndex := d.base q.level q.start (q.centres q.level)

def links (h : ℕ) (u v : V) :=
  d.base h u v :: (List.range h).map (fun i => d.extra h i (q.centres i) u v)

theorem direct_link (h : ℕ) (u v : V) : d.base h u v ∈ d.links q h u v :=
  List.mem_cons_self ..

structure Witness (w : Fin m → ℝ) (s : ℕ → ℝ) (f : V → X) (N : ℕ) : Prop where
  scales : ∀ h ≤ N, 0 < s h
  decreasing : Antitone s
  base_eq : ∀ h ≤ N, ∀ u v, w (d.base h u v) = scaled (s h) (dist (f u) (f v))
  extra_eq : ∀ h ≤ N, ∀ i < h, ∀ c u v, w (d.extra h i c u v) =
    scaled (s h) (collapse (f c) (2 * s i) (f u) (f v))

def Positive (N : ℕ) (y : Point m) :=
  (∀ h ≤ N, ∀ u v, 0 ≤ y (d.base h u v)) ∧
  ∀ h ≤ N, ∀ i < h, ∀ c u v, 0 ≤ y (d.extra h i c u v)

variable {d q} {w : Fin m → ℝ} {s : ℕ → ℝ} {f : V → X} {y : Point m}
  {h : ℕ} {u v : V} {p : List (Fin m)}

theorem positive_links (hp : d.Positive N y) (hh : h ≤ q.level) :
    ∀ a b i, i ∈ d.links q h a b → 0 ≤ y i := by
  intro a b i hi
  have hn := hh.trans (Nat.le_of_lt_succ q.level.isLt)
  rcases List.mem_cons.mp hi with rfl|he
  · exact hp.1 h hn a b
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    exact hp.2 h hn k (List.mem_range.mp hk) _ _ _

theorem Witness.leg (hw : d.Witness w s f N) (hh : h ≤ q.level)
    {S : Finset V} (hp : LabelWalk (d.links q h) S u v p) :
    Leg w s (f ∘ q.centres) h (f u) (f v) p := by
  have hn := hh.trans (Nat.le_of_lt_succ q.level.isLt)
  induction hp with
  | nil => exact .nil _
  | cons _ hi _ ih =>
    refine .cons ?_ ih
    rcases List.mem_cons.mp hi with rfl|he
    · exact Or.inl (hw.base_eq h hn _ _)
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
      have hl := List.mem_range.mp hk
      exact Or.inr ⟨k,hl,hw.extra_eq h hn k hl _ _ _⟩

variable [DecidableEq V] [Fintype V]

def paths (d : Coordinates V m) (vertices : List V) (q : Probe V N) (y : Point m) (h : ℕ) :=
  Bellman.shortest (d.links q h) (d.base h) y vertices q.start (q.centres h)

def selected (d : Coordinates V m) (vertices : List V) (q : Probe V N) (y : Point m) :=
  bundle (d.paths vertices q y) q.level

variable {vertices : List V}

theorem paths_spec (hv : ∀ a, a ∈ vertices) (hp : d.Positive N y) (hh : h ≤ q.level) :
    let l := d.paths vertices q y h
    LabelWalk (d.links q h) Finset.univ q.start (q.centres h) l ∧
      l.length ≤ Fintype.card V ∧
      ∀ p, LabelWalk (d.links q h) Finset.univ q.start (q.centres h) p →
        cost y l ≤ cost y p :=
  Bellman.shortest_spec (d.direct_link q h) hv (positive_links hp hh) _ _

theorem selected_lengths (hv : ∀ a, a ∈ vertices) (hp : d.Positive N y) (q : Probe V N) :
    (d.selected vertices q y).length ≤ N+1 ∧
    ∀ l ∈ d.selected vertices q y, l.length ≤ Fintype.card V := by
  constructor
  · simpa only [selected,bundle,List.length_map,List.length_range] using (Nat.succ_le_of_lt q.level.isLt)
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact (paths_spec hv hp (Nat.le_of_lt_succ (List.mem_range.mp hk))).2.1

theorem Witness.selected_valid (hw : d.Witness w s f N)
    (hv : ∀ a, a ∈ vertices) (hp : d.Positive N y) (q : Probe V N) :
    w (d.targetIndex q) ≤ cost w (d.selected vertices q y).flatten := by
  unfold targetIndex
  have hj : q.level.val ≤ N := Nat.le_of_lt_succ q.level.isLt
  rw [hw.base_eq _ hj,dist_comm]
  exact first_failure (fun k hk => hw.scales k (hk.trans hj)) hw.decreasing
    (d.paths vertices q y) (fun _ hh => hw.leg hh (paths_spec hv hp hh).1)

end Coordinates

end KiwiLean.R412.Adaptive
