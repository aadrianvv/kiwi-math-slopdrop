import KiwiLean.R412.AverageStretch
import KiwiLean.R412.EdgeWindows

/-!
# R412 §§4,8: weighted local labels of a spanning-tree list

The weights count occurrences across all anchors and divide only by
the size of the tree list. This is the normalization used in the
simultaneous crowd test. A single chosen anchor may use the whole
global ticket and exception budgets.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Finset Tuples

variable {X I A J E Ω : Type*} [Fintype I] [Nonempty I] [Fintype J]

/-- Joint weights over tree-label occurrences at all anchors. -/
def mass (tickets : A → J → X → Finset I) (a : A) (x : X) : ℝ :=
  (∑ j, ((tickets a j x).card : ℝ)) / Fintype.card I

def exceptions (bad : J → I → Finset X) : ℝ :=
  (∑ j, ∑ i, ((bad j i).card : ℝ)) / Fintype.card I

theorem mass_anchor (tickets : A → J → X → Finset I) (a : A) (j : J) (x : X) :
    ((tickets a j x).card : ℝ) ≤ Fintype.card I * mass tickets a x := by
  have hn : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [mass,mul_div_cancel₀ _ hn]
  exact single_le_sum (f := fun k => ((tickets a k x).card:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (mem_univ j)

theorem exceptions_anchor (bad : J → I → Finset X) (j : J) :
    ∑ i, ((bad j i).card : ℝ) ≤ Fintype.card I * exceptions bad := by
  have hn : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [exceptions,mul_div_cancel₀ _ hn]
  exact single_le_sum (f := fun k => ∑ i, ((bad k i).card:ℝ))
    (fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (mem_univ j)

variable [Fintype X] [DecidableEq X] [Fintype A]
    {R : A → Ω → X → X → Prop} {σ : Ω} {B : ℝ}
    {G : SimpleGraph X} {F : I → SimpleGraph X} {S : Finset X} {U L W : ℝ} {M : ℕ}

theorem anchor_order (H : Temporary X E) (tickets : A → J → X → Finset I)
    (bad : J → I → Finset X) (hg : G.Connected) (hF : TreeList G F W)
    (o : J → X) (j : J) (r : ℕ)
    (hS : ∀ x ∈ S, 2 * G.dist (o j) x ≤ r)
    (hB : 0 ≤ B) (hσ : ¬overload (mass tickets) R B σ)
    (edge : A → E) (radius : A → ℝ) (hr : ∀ a, 1 ≤ radius a)
    (active : A → X → Prop) (ha : ∀ a x, active a x → H.onEdge (edge a) x)
    (hR : ∀ a x y, active a x → active a y →
      ⌊H.pos (edge a) x/radius a⌋ = ⌊H.pos (edge a) y/radius a⌋ → R a σ x y)
    (f : E) (z : X) (hz : H.onEdge f z)
    (hbin : ∀ y ∈ S, H.onEdge f y ∧ |H.pos f y - H.pos f z| ≤ 4*U)
    (hanc : ∀ i y, y ∈ S → ∀ x, ancestor G (F i) (o j) r y x →
      x ∈ bad j i ∨ ∃ a, i ∈ tickets a j x ∧ active a x ∧
        ∃ c, H.Trip x y c ∧ c ≤ L*radius a)
    (hU : 0 ≤ U) (hM : L + 4*U ≤ M) :
    ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧
      variation G l ≤ 4*(exceptions bad + Fintype.card A * ((3*(2*M+1) : ℕ):ℝ) * B) := by
  refine H.bin_order (fun a => tickets a j) (fun i => used G (F i) (o j) r S)
    (bad j) hg (fun i => (used_forest hg (hF.tree i) (hF.sub i) hS).some)
    hB (fun a => mass_anchor tickets a j) hσ edge radius hr active ha hR f z hz hbin
    ?_ hU hM (exceptions_anchor bad j)
  intro i x hx
  obtain ⟨y,hy,hh⟩ := mem_used.mp hx
  rcases hanc i y hy x hh with hb|⟨a,ht,hu,hc⟩
  · exact .inl hb
  exact .inr ⟨a,ht,hu,y,hy,hc⟩

end KiwiLean.R412.Routing
