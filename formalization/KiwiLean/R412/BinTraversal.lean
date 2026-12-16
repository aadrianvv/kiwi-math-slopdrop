import KiwiLean.R412.BinCourses

/-!
# R412 §8: no missing full bin and bounded routed jumps

Only the two end groups may be exceptional singleton junctions. The
nonempty ordinary bins have strictly increasing grid indices; there
is no assumption that these indices are consecutive. For a cyclic host
we use a traversal witness on this particular edge, not connectivity
of the source alone.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Routing.Course
open Markers

variable {X : Type*} {G : SimpleGraph X} {U T K : ℝ} {C : Course X}
    {i j : ℕ} {x y : X}

structure Binned (C : Course X) (U : ℝ) where
  bin : ℕ → ℕ
  order : ∀ i j x y, C.atGroup i x → C.atGroup j y → i < j → C.pos x ≤ C.pos y
  width : ∀ i x y, C.atGroup i x → C.atGroup i y → C.pos y ≤ C.pos x + 4*U
  indices : ∀ i j, 0 < i → i < j → j+1 < C.n → bin i < bin j
  grid : ∀ i x, C.atGroup i x → 0 < i → i+1 < C.n →
    bin i * (4*U) ≤ C.pos x ∧ C.pos x < (bin i + 1 : ℝ)*(4*U)

/-- Successive projected positions on the crossing path may move
backwards. Strictly interior points belong to an assigned group. -/
structure Traversal (C : Course X) (U : ℝ) where
  p : ℕ → ℝ
  steps : ℕ
  start : ∀ x ∈ C.order, p 0 ≤ C.pos x
  finish : ∀ x ∈ C.order, C.pos x ≤ p steps
  jump : ∀ i < steps, p (i+1) ≤ p i + U
  hit : ∀ i, 0 < i → i < steps → p 0 < p i → p i < p steps →
    ∃ z ∈ C.order, C.pos z = p i

theorem atGroup.mem (h : C.atGroup i x) : x ∈ C.order := C.mem_order.mpr ⟨i,h⟩

theorem Binned.gap (B : C.Binned U) (P : C.Traversal U) (hU : 0 < U)
    (hx : C.atGroup i x) (hy : C.atGroup (i+1) y) :
    |C.pos x - C.pos y| ≤ 12*U := by
  have hxy := B.order _ _ _ _ hx hy (by omega)
  refine abs_le.mpr ⟨?_,by linarith⟩
  by_contra! hgap
  have hs := P.start x hx.mem
  have ht := P.finish y hy.mem
  obtain ⟨k,hk,hkn,hlo,hhi,_⟩ := first_passage P.p (a := C.pos x + 5*U)
    (by linarith) (by linarith) P.jump
  have hk' : k < P.steps := hkn.lt_of_ne (by intro h; rw [h] at hhi; linarith)
  obtain ⟨z,hz,hpos⟩ := P.hit k hk hk' (by linarith) (by linarith)
  obtain ⟨j,hj⟩ := C.mem_order.mp hz
  rcases lt_trichotomy j i with hj'|hj'|hj'
  · linarith [B.order _ _ _ _ hj hx hj']
  · subst j
    linarith [B.width _ _ _ hx hj]
  rcases eq_or_lt_of_le (show i+1 ≤ j from hj') with hh|hh
  · subst j
    linarith [B.width _ _ _ hj hy]
  · linarith [B.order _ _ _ _ hy hj hh]

private theorem group_point (C : Course X) (i : ℕ) (hi : i < C.n) : ∃ u, C.atGroup i u :=
  ⟨_,hi,List.head_mem (C.filled i hi)⟩

theorem Binned.few (B : C.Binned U) (hU : 0 < U)
    (hx : C.atGroup i x) (hy : C.atGroup j y)
    (hxy : |C.pos x - C.pos y| ≤ U) : j ≤ i+3 := by
  by_contra! hh
  have hn := hy.1
  obtain ⟨u,hu⟩ := C.group_point (i+1) (by omega)
  obtain ⟨v,hv⟩ := C.group_point (i+3) (by omega)
  have hc : (B.bin (i+1) : ℝ) + 2 ≤ B.bin (i+3) := by
    have ha := B.indices (i+1) (i+2) (by omega) (by omega) (by omega)
    have hb := B.indices (i+2) (i+3) (by omega) (by omega) (by omega)
    exact_mod_cast (show B.bin (i+1) + 2 ≤ B.bin (i+3) by omega)
  have ha := B.order _ _ _ _ hx hu (by omega)
  have hb := B.order _ _ _ _ hv hy hh
  have h₁ := (B.grid _ _ hu (by omega) (by omega)).2
  have h₂ := (B.grid _ _ hv (by omega) (by omega)).1
  linarith [(abs_le.mp hxy).1,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*U)]

/-- Same-edge inverse locality is all that routing needs. -/
def Local (C : Course X) (G : SimpleGraph X) (U T : ℝ) :=
  ∀ x ∈ C.order, ∀ y ∈ C.order, |C.pos x - C.pos y| ≤ 100*U → gd G x y ≤ T

theorem Binned.routed_jump (B : C.Binned U) (P : C.Traversal U)
    (hU : 0 < U) (hK : 0 ≤ K) (hT : 0 ≤ T) {H : Net X} (hi : Installed H G C.order)
    (htour : ∀ i < C.n, variation G (C.group i) ≤ K) (hl : C.Local G U T)
    (hx : x ∈ C.order) (hy : y ∈ C.order) (hxy : |C.pos x - C.pos y| ≤ U) :
    Within H x y (4*K+3*T) := by
  have hgap (i : ℕ) (u v : X) (hu : C.atGroup i u) (hv : C.atGroup (i+1) v) :
      gd G u v ≤ T :=
    hl _ hu.mem _ hv.mem (le_trans (B.gap P hU hu hv) (by linarith))
  have go {i j : ℕ} {u v : X} (hu : C.atGroup i u) (hv : C.atGroup j v)
      (hij : i ≤ j) (hpos : |C.pos u - C.pos v| ≤ U) : Within H u v (4*K+3*T) := by
    have hh := B.few hU hu hv hpos
    have hj : ((j-i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show j-i ≤ 3 by omega)
    refine (C.through hi htour hgap hu hv hij).mono ?_
    linarith [mul_le_mul_of_nonneg_right hj (add_nonneg hT hK)]
  obtain ⟨i,hi⟩ := C.mem_order.mp hx
  obtain ⟨j,hj⟩ := C.mem_order.mp hy
  rcases le_total i j with hij|hij
  · exact go hi hj hij hxy
  · exact (go hj hi hij (by rwa [abs_sub_comm])).symm

end KiwiLean.R412.Routing.Course
