import KiwiLean.R412.CatalogueRead

/-!
# R412: the executable rejection test is exactly the crowded event

The same realized rational metric drives the assigned cells and
the observed label diameters. Every maximizing assignment is counted,
including all winning ties at either endpoint.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000
open scoped Classical
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Bump.Exact Perturbation Perturbation.Exact Shifts.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] [DecidableEq E] {T : R.Trial} (H : R.LocalTests)
    {s : R.Output} (hs : T.Explains s)
    (W : Series T.D (levels (Fintype.card X)) R.M)

include hs

theorem Trial.Explains.panel {c : B} (P : R.Panel c) (a : P.Pick)
    (r : ℚ) (σ : Grid X E R.b) (x y : X) :
    (P.nameQ a).sharing s.S s.d W.color r σ x y = true ↔
      (P.job T H a).relation W r σ x y := by
  let Z := (P.nameQ a).channels s.S
  let A := P.job T H a
  have he (u : X) (v : Grid X E R.b) (e : P.F) :
      (Z.scores s.d W.color u v e:ℝ) = A.scores W u v e :=
    Channels.Models.scores_eq W (hs.reads.channels P a H) hs.metric _ _ _
  have ht (z : X) : (P.nameQ a).tag z = true ↔ z ∈ {y | R.atlas.tag y = c} :=
    decide_eq_true_iff
  exact (hs.reads.cuts P a H).sharing_iff P.o P.leaf a.val.1 a.val.2.1 a.val.2.2
    r he ht a.property σ x y

namespace Catalogue

variable [Fintype B] (C : R.Catalogue) {raw : E → X → ℚ} {u : X → Bool}

omit [Fintype B] in
theorem shares (a : C.Test) (σ : Grid X E R.b) (x y : X) :
    ((C.menu raw u).names a).sharing s.S s.d W.color ((C.menu raw u).width a) σ x y = true ↔
      (C.jobs T H a).relation W (C.radius a) σ x y := by
  rw [← C.width_eq (raw := raw) (u := u) a]
  exact hs.panel H W (C.panel a.1.1) a.1.2 _ σ x y

theorem fails (hu : ∀ x, u x = true ↔ R.aux x) (σ : Grid X E R.b) :
    (C.menu raw u).fails R.tables s W.color σ = true ↔
      T.crowded W (C.jobs T H) C.radius σ := by
  have hw (a : C.Test) (x : X) :
      (weight R.tables.labels (C.menu raw u).label s.d ((C.menu raw u).width a) x:ℝ) =
        observed R.sheet.labels labelVertex T.D (C.radius a) x := by
    rw [← C.width_eq (raw := raw) (u := u) a]
    exact weight_eq R.labels_eq hs.metric labelVertex _ _
  have hf := over_iff hw (C.shares H hs W (raw := raw) (u := u))
    ((C.menu raw u).ceilingQ R.tables R.M (levels (Fintype.card X))) σ
  rw [C.ceiling_eq hu] at hf
  exact hf

#print axioms Trial.Explains.panel
#print axioms fails
end Catalogue
end KiwiLean.R412.Routing.Scheme
