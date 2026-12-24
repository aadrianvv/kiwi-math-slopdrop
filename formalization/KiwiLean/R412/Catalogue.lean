import KiwiLean.R412.PanelChoice

/-!
# R412: the complete constant-size list and its dyadic bands

Use all tags and all separating ordered-leaf-pair / edge triples.
This list is fixed independently of the draw. A realization picks
one triple per vertex; the literal projection in its own chart is
the predicted coordinate for that triple, with ties retained.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype L]
  (R : Scheme X J I B L E)

structure Catalogue where
  panel : ∀ c, R.Panel c

namespace Catalogue

variable {R} (C : R.Catalogue) [Fintype X]

abbrev Pick := Σ c, (C.panel c).Pick
abbrev Test := C.Pick × Fin (levels (Fintype.card X)+1)

def radius (a : C.Test) : ℝ := 2^a.2.val

theorem radius_one (a : C.Test) : 1 ≤ C.radius a :=
  one_le_pow₀ (by norm_num)

variable [Fintype E]

theorem count [Fintype B] :
    Fintype.card C.Test ≤ Fintype.card B*Fintype.card E*(Fintype.card E+1)^2*
      (levels (Fintype.card X)+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ ∑ _ : B, Fintype.card E*(Fintype.card E+1)^2 :=
      sum_le_sum fun c _ => (C.panel c).pick_count
    _ = _ := by simp [mul_assoc]

variable [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
  (T : R.Trial) (H : R.LocalTests) (W : Series T.D (levels (Fintype.card X)) R.M)
  (σ : Grid X E R.b)

def job (p : C.Pick) := (C.panel p.1).job T H p.2
def jobs (a : C.Test) := C.job T H a.1

def edge (p : C.Pick) := (C.panel p.1).S.name p.2.val.1

structure Choice where
  pick : X → C.Pick
  tag : ∀ x, R.atlas.tag x = (pick x).1
  t : X → ℝ
  nn : ∀ x, 0 ≤ t x
  upper : ∀ x, t x ≤ ((C.panel (pick x).1).tree T H).cost (pick x).2.val.1
  valid : ∀ x, (C.panel (pick x).1).Realized T H W σ x (pick x).2 (t x)

theorem choose_all (ha : ∃ u, R.aux u) : Nonempty (C.Choice T H W σ) := by
  have hh (x : X) := (C.panel (R.atlas.tag x)).choose_pick T H W σ ha x
  choose p t hn hu hv using hh
  exact ⟨⟨fun x => ⟨R.atlas.tag x,p x⟩,fun _ => rfl,t,hn,hu,hv⟩⟩

end Catalogue
end KiwiLean.R412.Routing.Scheme
