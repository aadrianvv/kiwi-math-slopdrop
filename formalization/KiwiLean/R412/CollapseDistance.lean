import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-!
# R412 §5: collapse the complement of an open ball

The host may be continuous. The infimum includes the direct route
also when the collapsed set is empty. A radial function at a smaller
scale is constant on the collapsed set and so remains Lipschitz.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {X : Type*} [PseudoMetricSpace X]

def routes (b : X) (R : ℝ) (u v : X) : Set ℝ :=
  {t | t = dist u v ∨ ∃ a c : X, R ≤ dist a b ∧ R ≤ dist c b ∧ t = dist u a + dist c v}

def collapse (b : X) (R : ℝ) (u v : X) := sInf (routes b R u v)

variable {b u v w : X} {R s : ℝ}

theorem direct_route : dist u v ∈ routes b R u v := Or.inl rfl

theorem routes_nonempty : (routes b R u v).Nonempty := ⟨_,direct_route⟩

theorem route_nonneg {z : ℝ} (hz : z ∈ routes b R u v) : 0 ≤ z := by
  rcases hz with rfl|⟨a,c,_,_,rfl⟩
  · exact dist_nonneg
  · exact add_nonneg dist_nonneg dist_nonneg

theorem collapse_nonneg : 0 ≤ collapse b R u v :=
  le_csInf routes_nonempty fun _ ht => route_nonneg ht

theorem collapse_le {z : ℝ} (hz : z ∈ routes b R u v) : collapse b R u v ≤ z :=
  csInf_le ⟨0,fun _ ht => route_nonneg ht⟩ hz

theorem collapse_le_dist : collapse b R u v ≤ dist u v := collapse_le direct_route

@[simp] theorem collapse_self : collapse b R u u = 0 :=
  le_antisymm (collapse_le_dist.trans (dist_self u).le) collapse_nonneg

theorem collapse_symm (b : X) (R : ℝ) (u v : X) : collapse b R u v = collapse b R v u := by
  suffices hh : ∀ i j, collapse b R i j ≤ collapse b R j i from le_antisymm (hh u v) (hh v u)
  intro i j
  apply le_csInf routes_nonempty
  rintro t (rfl|⟨a,c,ha,hc,rfl⟩)
  · rw [dist_comm]; exact collapse_le_dist
  · exact collapse_le (.inr ⟨c,a,hc,ha,by rw [dist_comm j a, dist_comm c i,add_comm]⟩)

theorem collapse_triangle (b : X) (R : ℝ) (u v w : X) :
    collapse b R u w ≤ collapse b R u v + collapse b R v w := by
  apply sub_le_iff_le_add.mp
  apply le_csInf routes_nonempty
  intro t ht
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply le_csInf routes_nonempty
  intro z hz
  rw [sub_le_iff_le_add, add_comm]
  rcases ht with rfl|⟨a,c,ha,hc,rfl⟩ <;> rcases hz with rfl|⟨d,e,hd,he,rfl⟩
  · exact collapse_le_dist.trans (dist_triangle u v w)
  · have hh : collapse b R u w ≤ dist u d + dist e w := collapse_le (.inr ⟨d,e,hd,he,rfl⟩)
    linarith [dist_triangle u v d]
  · have hh : collapse b R u w ≤ dist u a + dist c w := collapse_le (.inr ⟨a,c,ha,hc,rfl⟩)
    linarith [dist_triangle c v w]
  · have hh : collapse b R u w ≤ dist u a + dist e w := collapse_le (.inr ⟨a,e,ha,he,rfl⟩)
    linarith [dist_nonneg (x := c) (y := v),dist_nonneg (x := v) (y := d)]

def scaled (s d : ℝ) := min 1 (d / s)
def radial (s : ℝ) (x u : X) := scaled s (dist u x)

theorem scaled_nonneg (hs : 0 < s) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ scaled s d :=
  le_min zero_le_one (div_nonneg hd hs.le)

theorem scaled_one (hs : 0 < s) {d : ℝ} (hd : s ≤ d) : scaled s d = 1 :=
  min_eq_left ((one_le_div hs).mpr hd)

theorem radial_bound (hs : 0 < s) (x u : X) : 0 ≤ radial s x u ∧ radial s x u ≤ 1 :=
  ⟨scaled_nonneg hs dist_nonneg,min_le_left _ _⟩

theorem radial_lipschitz (hs : 0 < s) (x u v : X) :
    |radial s x u - radial s x v| ≤ dist u v / s := by
  apply (abs_min_sub_min_le_max 1 _ 1 _).trans
  rw [sub_self,abs_zero,← sub_div,abs_div,abs_of_pos hs]
  exact max_le (div_nonneg dist_nonneg hs.le)
    (div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hs.le)

theorem radial_collapse (hs : 0 < s) {x : X} (hx : dist x b + s ≤ R) (u v : X) :
    |radial s x u - radial s x v| ≤ scaled s (collapse b R u v) := by
  have he (z : X) (hz : R ≤ dist z b) : radial s x z = 1 :=
    scaled_one hs (by linarith [dist_triangle z x b])
  apply le_min
  · exact abs_sub_le_iff.mpr ⟨by linarith [(radial_bound hs x u).2,(radial_bound hs x v).1],
      by linarith [(radial_bound hs x v).2,(radial_bound hs x u).1]⟩
  · apply (le_div_iff₀ hs).mpr
    apply le_csInf routes_nonempty
    rintro z (rfl|⟨a,c,ha,hc,rfl⟩)
    · exact (le_div_iff₀ hs).mp (radial_lipschitz hs x u v)
    · apply (le_div_iff₀ hs).mp
      rw [add_div]
      have h := abs_sub_le (radial s x u) (radial s x a) (radial s x v)
      rw [he a ha,← he c hc] at h
      have h' := radial_lipschitz hs x u a
      rw [he a ha,← he c hc] at h'
      exact h.trans (add_le_add h' (radial_lipschitz hs x c v))

end KiwiLean.R412.Adaptive
