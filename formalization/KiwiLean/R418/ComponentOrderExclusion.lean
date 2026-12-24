import KiwiLean.R418.ComponentAction
import KiwiLean.R418.OrderedExtraction
import KiwiLean.R418.HiddenOrderGrowth
import Mathlib.Data.Rat.Denumerable

/-! A singleton order in the actual component quotient forces infinite
normalized lower labelled rate in the *original* group. This proves all
of the order-exclusion argument in Lemma 5, including extraction over
real parameters, independent of BL and BBH. The external NIP/instability
and stable/nonmonadically-stable classifications still remain separate. -/
namespace KiwiLean.R418
open Filter
open scoped ENNReal
variable {α : Type*} [Infinite α]

theorem component_order_implies_liminf_top (G : Subgroup (Equiv.Perm α))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ))) (contains : (componentAction G ℚ).range ≤ Q)
    {k : ℕ} (a : Fin k → GenuineComponents G ℚ) (U : ℕ → GenuineComponents G ℚ)
    (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool))
    (ordered : ∀ i j, comparisonAt Q ψ a (U i) (U j) ↔ i<j) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  classical
  let π := componentOf G ℚ
  let b (i : Fin k) := (a i).out
  let W (i : ℕ) := (U i).out
  let R (x y : α) := comparisonAt Q ψ a (π x) (π y)
  have ar (i : Fin k) : π (b i)=a i := (a i).out_eq
  have wr (i : ℕ) : π (W i)=U i := (U i).out_eq
  have inv (g : Equiv.Perm α) (hg : g∈G) (fix : ∀x∈parameterEntries b,g x=x) (x y : α) : R (g x) (g y) ↔ R x y := by
    let gg : G := ⟨g,hg⟩
    let h : Q := ⟨componentPermutation G ℚ gg,contains ⟨gg,rfl⟩⟩
    have he (z : α) : h.val (π z)=π (g z) := rfl
    have same : h.val ∘ a=a := by
      funext i
      rw [Function.comp_apply,← ar i,he,fix]
      exact Finset.mem_image_of_mem b (Finset.mem_univ _)
    have H := comparisonAt_transport Q ψ a (π x) (π y) h
    rw [same,he,he] at H
    exact H
  obtain ⟨I,sorted,ind⟩ := ordered_orbit_indiscernibles (nonempty_equiv_of_countable.some : ℕ ≃ ℚ) G b oligo R inv W (by
    intro i j
    simpa only [R,wr] using ordered i j)
  have neq (i j : ℚ) (lt : i<j) : π (I i)≠π (I j) := by
    intro eq
    have yes := (sorted i j).mpr lt
    have no := (sorted j j).not.mpr (lt_irrefl j)
    unfold R at yes no
    rw [eq] at yes
    exact no yes
  have distinct (i j : ℚ) (h : i≠j) : π (I i)≠π (I j) := by
    rcases lt_or_gt_of_ne h with h|h
    · exact neq i j h
    · exact (neq j i h).symm
  let J : ℚ ↪ α := ⟨I,fun i j h => by by_contra v; exact distinct i j v (congrArg π h)⟩
  have empty : OrbitIndiscernibleOn G J Set.univ ∅ :=
    fun n p q hp hq => MatchOrbit.mono (Finset.empty_subset _) (ind n p q hp hq)
  have transV : ∀ i j : ℚ, i≠j → ¬Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ℚ)) (J i) (J j) :=
    fun i j ne conn => distinct i j ne (Quotient.sound conn)
  obtain ⟨φ,hφ⟩ := formula_of_parameter_invariance G b oligo (fun v : Bool→α => R (v false) (v true)) (by
    intro v w h
    obtain ⟨g,hg,fix,move⟩ := h
    exact (inv g hg fix _ _).symm.trans (by rw [move,move]))
  have comparison (x y : α) : comparisonAt G φ b x y ↔ R x y := hφ (fun t=>cond t y x)
  apply hidden_parameter_order_liminf_top G oligo φ
  intro m
  obtain ⟨S,_,hs⟩ := (Set.infinite_univ : (Set.univ : Set ℚ).Infinite).exists_subset_card_eq m
  let p := S.orderEmbOfFin hs
  refine ⟨b,J ∘ p,fun i j => ((comparison _ _).trans (sorted _ _)).trans p.lt_iff_lt,?_⟩
  exact freely_reorders_component_transversal J empty transV m p

#print axioms component_order_implies_liminf_top
end KiwiLean.R418
