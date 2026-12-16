import KiwiLean.R412.StarRecords
import KiwiLean.R412.StarSources
import KiwiLean.R412.ProfileLane

/-!
# R412: deriving the two profile-carrying tests

The alternatives on an edge say where it lies and what its
incident labels and endpoint names are. The projection rule
tracks a literal identity or a prescribed zero of the LP.
Every regular or normalized metric respecting those zeros reads
the supported edge distances directly in the projected chart.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.StarPlan
open Adaptive

variable {X I B L E : Type*} {N : ℕ} {S : Sheet X I B L E N} (V : StarPlan S.atlas E)

def Situated (e : E) :=
  (∃ f, V.long f = e ∧ (S.ruler e).left = S.atlas.gate f ∧
    (S.ruler e).right = S.atlas.head f ∧
    ∀ x ∈ S.support e, StarData.incident S.atlas f x) ∨
  (∃ c, e ∈ V.short c ∧ ∀ x ∈ S.support e, S.atlas.tag x = c)

def Substitutes := ∀ e x, V.project e x = x ∨ (S.ruler e).tied x (V.project e x)

variable {V} {g : E → PseudoMetricSpace X}

theorem Substitutes.equal (H : V.Substitutes) (hg : S.Tied g) (e : E) (x : X) :
    pdist (g e) x (V.project e x) = 0 := by
  rcases H e x with h|h
  · rw [h,pdist_zero]
  · exact hg e x _ h

theorem Substitutes.compare (H : V.Substitutes) (hg : S.Tied g) (e : E) (x y : X) :
    pdist (g e) (V.project e x) (V.project e y) = pdist (g e) x y := by
  have hx := H.equal hg e x
  have hy := H.equal hg e y
  have hz (u v w : X) (h : pdist (g e) u v = 0) :
      pdist (g e) u w = pdist (g e) v w := by
    have hu := pdist_tri (g e) u v w
    have hv := pdist_tri (g e) v u w
    rw [pdist_sym _ v u] at hv
    linarith
  rw [← hz _ _ _ hx,pdist_sym,← hz _ _ _ hy,pdist_sym]

variable {e : E} {J : Type*} [Fintype J] {Q : Net X J} {b : ℝ}

theorem Situated.carried (U : V.Situated e) (H : V.Substitutes) (G : V.GateEnds)
    (hg : S.Tied g) (hb : 0 < b) (hl : Q.left = (S.ruler e).left)
    (hr : Q.right = (S.ruler e).right) (hq : ∀ x y, Q.direct x y (pdist (g e) x y)) :
    Q.Carried (V.array g hb) b (S.support e) := by
  have hh (x y : X) : Q.direct x y (b*pdist (V.coordinate g hb e) x y) := by
    change Q.direct x y (b*(pdist (g e) (V.project e x) (V.project e y)/b))
    rw [H.compare hg,mul_div_cancel₀ _ hb.ne']
    exact hq _ _
  rcases U with ⟨f,hf,ha,hb',hs⟩|⟨c,hc,hs⟩
  · left
    refine ⟨f,hl.trans ha,hr.trans hb',hs,?_⟩
    change ∀ x y, Q.direct x y (b*pdist (V.coordinate g hb (V.long f)) x y)
    rw [hf]
    exact hh
  · right
    refine ⟨c,V.coordinate g hb e,hs,fun x y => ?_,fun f _ => ?_,hh⟩
    · exact single_le_sum (f := fun u => pdist (V.coordinate g hb u) x y)
        (fun _ _ => pdist_nn ..) hc
    · refine ⟨V.project e (S.atlas.gate f),?_,?_⟩
      · rw [hl,hr]
        exact G e f
      · change pdist (g e) _ _/b = 0
        rw [H.compare hg,H.equal hg,zero_div]

end KiwiLean.R412.StarPlan
