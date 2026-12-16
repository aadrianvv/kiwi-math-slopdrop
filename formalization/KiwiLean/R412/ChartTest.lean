import KiwiLean.R412.DyadicArray
import KiwiLean.R412.LocalAssignment

/-!
# R412: the geometric input for a weighted-bin test

Each scale and star assignment supplies its own rooted tree, fixed tag,
oriented chart reader, and relation of belonging to its same assigned
bin. The separator premise concerns only deterministic scores,
support/forbidden tests and a prefix witness. No probabilistic bounds,
private variables, or global Lipschitz comparison are assumed.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Perturbation
open Tuples

def separationFactor (b T₀ : ℝ) := 100*b^2*(1+T₀)

def amplification (b : ℝ) (l M : ℕ) := 1000*b^2*(((l+4:ℕ):ℝ)*M)

theorem separationFactor_one {b T₀ : ℝ} (hb : 1 ≤ b) (hT : 0 ≤ T₀) :
    1 ≤ separationFactor b T₀ := by
  unfold separationFactor
  nlinarith [mul_nonneg (sq_nonneg b) hT]

variable {X G : Type*} [Fintype X] [Fintype G] {l M m : ℕ}
    {D : PseudoMetricSpace X}

inductive ChartTest (P : Series D l M) (aux : Finset X) (b T₀ r : ℝ)
    (R : (Slots X G l M → Fin m) → X → X → Prop) : Prop
  | mk {V E J : Type} [Fintype E] [Fintype J] (T : SplitTree V E) (o : V) (leaf : J → V)
      (g : E) (i j : J) (H : Reader X G E) (tag : Set X) (bin : ℝ → Set ℝ)
      (ho : ∀ f, T.side f o = false) (hl : T.spans leaf) (hk : (Fintype.card E:ℝ) ≤ b)
      (hsep : T.side g (leaf i) ≠ T.side g (leaf j))
      (haux : ∀ u ∈ aux, ∀ f, u ∈ H.forbidden f)
      (hbin : ∀ t, ∀ u ∈ bin t, ∀ v ∈ bin t, |u-v| ≤ r)
      (hf : T.follows o leaf g i j (P.array H).scores bin R)
      (ht : ∀ σ x y, R σ x y → x ∈ tag ∧ y ∈ tag)
      (h : ∀ x ∈ tag, (∃ σ S, T.assigned o leaf g i j ((P.array H).scores (m := m) x σ) S) →
        ∀ y ∈ H.forbidden g, y ∉ aux → ∃ u ∈ aux, ∃ e c B,
          (P.array H).Separator T g e c x y u b (amplification b l M) T₀ B)

theorem ChartTest.certifies {P : Series D l M} {aux : Finset X} {b T₀ r : ℝ}
    {R : (Slots X G l M → Fin m) → X → X → Prop} (ht : ChartTest P aux b T₀ r R)
    (hm : 0 < m) (hb : 1 ≤ b) (hT : 0 ≤ T₀) (hr : 1 ≤ r)
    (hd : ∀ x y, pdist D x y ≤ 2^l) :
    StarTest (pdist D) aux ((M:ℝ)*separationFactor b T₀) r R := by
  cases ht with
  | mk T o leaf g i j H tag bin ho hl hk hsep haux hbin hf ht h =>
    have hC := separationFactor_one hb hT
    have hL : 0 < (((l+4:ℕ):ℝ)*M) := by have := P.pos; positivity
    have hA : 0 < amplification b l M := by
      have hb' : 0 < b := by linarith
      unfold amplification
      positivity
    refine (P.array H).local_test T o leaf g i j tag hm hC (P.covers H hC hr hd g)
      hsep ?_ bin hbin R hf ht
    intro x hx σ S hs y hy
    by_cases ha : y ∈ aux
    · exact ⟨y,ha,le_mul_of_one_le_left (pdist_nn _ _ _) hC⟩
    obtain ⟨u,hu,_,_,_,he⟩ := h x hx ⟨σ,S,hs⟩ y hy ha
    exact ⟨u,hu,(P.array H).separator_distance T ho hl hk hb hL.le hT hA
      (amplification_budget hb hL.le) (P.overlap H) (haux _ hu) he hs⟩

end KiwiLean.R412.Perturbation
