import KiwiLean.R412.InitialSeparator

/-!
# R412: the forbidden-distance bound on the actual trial

Every vertex having the specified maximizing pair and edge in its
own tag satisfies (12), on every draw of the common grid. The
auxiliary witness can be the far gate; that case needs no comparison
of any competing paths in a different chart.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Trial
open Adaptive Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  [DecidableEq X] (T : R.Trial) (H : R.LocalTests) (U : R.Pins)
  {V F K : Type} [Fintype F] [Fintype K]
  {n M m : ℕ} (W : Series T.D n M)
  {P : ChannelMap E F} {Q : SplitTree V F} {c : B}
  (Z : T.Gates P Q c (amplification R.b n M))

omit [Fintype F] [Fintype K] in
theorem gates_aux {A : ℝ} (u : X) (hu : R.aux u) (f : F) :
    u ∈ (W.array (T.reader P A)).forbidden f :=
  R.mem_forbidden.mpr (.inl hu)

include H U Z

theorem twelve {o : V} {leaf : K → V} (ho : ∀ f, Q.side f o = false)
    (hl : Q.spans leaf) {x y : X} (hx : R.atlas.tag x = c) {σ : Slots X E n M → Fin m}
    {S : Set ℝ} {a b : K} {g : F}
    (hs : Q.assigned o leaf g a b
      ((W.array (T.reader P (amplification R.b n M))).scores x σ) S)
    (hy : y ∈ R.forbidden (P.name g)) :
    ∃ u ∈ R.auxiliary, pdist T.D x u ≤ separationFactor R.b R.T₀*pdist T.D x y := by
  have ht := zero_le_one.trans H.T_large.1
  have hb : (1:ℝ) ≤ R.b := T.O.one
  have ha (u : X) (hu : R.aux u) : u ∈ R.auxiliary :=
    mem_filter.mpr ⟨mem_univ _,hu⟩
  by_cases h : R.aux y
  · exact ⟨y,ha _ h,le_mul_of_one_le_left (pdist_nn ..) (separationFactor_one hb ht)⟩
  obtain ⟨l,hc,⟨hg,hn⟩|hf⟩ := T.exit H U (Z.active x hx g) hy h
  · have hL : 0 < (((n+4:ℕ):ℝ)*M) := by have := W.pos; positivity
    have hA : 0 < amplification R.b n M := by
      have := zero_lt_one.trans_le hb
      unfold amplification
      positivity
    obtain ⟨_,_,he⟩ := T.initial_separator H U Z W hA.le hx hc hg hn
    have hk : (Fintype.card F:ℝ) ≤ R.b :=
      (Nat.cast_le.mpr (Fintype.card_le_of_injective _ P.name.injective)).trans H.edge_count
    exact ⟨_,ha _ (U.gate l),Cells.separator_distance _ Q ho hl hk hb hL.le ht hA
      (amplification_budget hb hL.le) (W.overlap _)
      (T.gates_aux W _ (U.gate l)) he hs⟩
  · exact ⟨_,ha _ (U.gate (R.atlas.rev l)),T.far_gate H U hc hf⟩

end KiwiLean.R412.Routing.Scheme.Trial
