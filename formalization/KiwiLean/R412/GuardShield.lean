import KiwiLean.R412.GuardMenu
import KiwiLean.R412.CatalogueAccept

/-!
# R412: the extra tag test is redundant on all actual grid outcomes

The proof applies the forbidden-distance theorem to the very
assignment named by the trial, simultaneously for both vertices.
Thus even a tie cannot make the arithmetic shield remove a pair.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
open scoped Classical
namespace KiwiLean.R412

namespace Perturbation.Exact.Name

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {l M k : ℕ}

theorem filtered (A : Name X E) (S : Signals X E) (aux : Finset X) (C : ℚ)
    (d : X → X → ℚ) (c : Paint X l M) (r : ℚ)
    (σ : Slots X E l M → Fin k) (x y : X)
    (h : A.sharing S d c r σ x y = true →
      A.shield S aux C d x = true ∧ A.shield S aux C d y = true) :
    A.sharingSafe S aux C d c r σ x y = A.sharing S d c r σ x y := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · simp only [sharingSafe,sharing,Cuts.sharing,Cuts.eligible,shield,Bool.and_eq_true]
    rintro ⟨⟨⟨⟨hx,_⟩,hp⟩,⟨⟨hy,_⟩,hq⟩⟩,he⟩
    exact ⟨⟨⟨hx,hp⟩,⟨hy,hq⟩⟩,he⟩
  intro hh
  obtain ⟨hx,hy⟩ := h hh
  simp only [sharingSafe,sharing,Cuts.sharing,Cuts.eligible,Bool.and_eq_true] at hh ⊢
  exact ⟨⟨⟨hx,hh.1.1.2⟩,⟨hy,hh.1.2.2⟩⟩,hh.2⟩

end Perturbation.Exact.Name

namespace Routing.Scheme
open Adaptive Bump Perturbation Perturbation.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [DecidableEq B] [DecidableEq E] {T : R.Trial} (H : R.LocalTests)
    {s : R.Output} (hs : T.Explains s)
    (W : Series T.D (levels (Fintype.card X)) R.M)

omit [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] [DecidableEq E]
    [DecidableEq B] [Fintype L] in
theorem barrier_eq (R : Scheme X J I B L E) :
    ((100*(R.b:ℚ)^2*(1+ampScale R.Δ R.M):ℚ):ℝ) = separationFactor R.b R.T₀ := by
  simp [separationFactor,ampScale_eq]

include H hs

theorem Trial.Explains.unshielded (hp : R.Pins) {c : B} (P : R.Panel c) (a : P.Pick)
    (r : ℚ) (σ : Grid X E R.b) (x y : X) :
    (P.nameQ a).sharingSafe s.S R.auxiliary (100*(R.b:ℚ)^2*(1+ampScale R.Δ R.M))
      s.d W.color r σ x y = (P.nameQ a).sharing s.S s.d W.color r σ x y := by
  apply Perturbation.Exact.Name.filtered
  intro h
  have hh := (hs.panel H W P a r σ x y).mp h
  let A := P.job T H a
  have hz (x : X) (hx : R.atlas.tag x = A.c)
      (ha : A.Q.assigned A.o A.leaf A.g A.a A.b (A.scores W x σ) Set.univ) :
      (P.nameQ a).shield s.S R.auxiliary (100*(R.b:ℚ)^2*(1+ampScale R.Δ R.M)) s.d x = true := by
    rw [Perturbation.Exact.Name.shield_iff _ hs.metric,barrier_eq,hs.reads.forbidden]
    exact ⟨decide_eq_true hx,fun _ hy => T.twelve H hp W A.gates A.root A.spans hx ha hy⟩
  exact ⟨hz x hh.1.1 hh.1.2,hz y hh.2.1.1 hh.2.1.2⟩

#print axioms Trial.Explains.unshielded
end Routing.Scheme
end KiwiLean.R412
