import KiwiLean.P6a.Poset
import KiwiLean.P6b.ExactDemands
import KiwiLean.P6b.ExactLower

/-! Exact minimum for a chain partition with few cross comparisons,
in the original extension-count API. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
    [Fintype I] [DecidableEq I] {m : I → ℕ} {s t d : ℕ}

theorem extensions_by_demands (e : Blocks m ≃ V) (hc : ChainBoxes e) :
    extensions V = (accepted (Fin (Fintype.card V)) m (demands e)).card := by
  let X := Fin (Fintype.card V)
  let code (w : X → I) (hw : w ∈ accepted X m (demands e)) (x : V) :=
    (sorted (mem_sdiff.mp hw).1 (e.symm x)).val
  unfold extensions
  symm
  refine card_bij code ?_ ?_ ?_
  · intro w hw
    have hh := (accepted_criterion e hc (mem_sdiff.mp hw).1).mp hw
    have hs : StrictMono (code w hw) := by
      intro x y h
      exact Fin.lt_def.mp (hh (e.symm x) (e.symm y) (by rwa [e.apply_symm_apply,e.apply_symm_apply]))
    refine mem_filter.mpr ⟨mem_orders.mpr ⟨hs.monotone,?_⟩,?_⟩
    · intro x
      exact Nat.le_sub_one_of_lt (sorted (mem_sdiff.mp hw).1 (e.symm x)).isLt
    · intro x y he
      exact e.symm.injective ((sorted (mem_sdiff.mp hw).1).injective (Fin.ext he))
  · intro w hw u hu he
    have hw' := (mem_sdiff.mp hw).1
    have hu' := (mem_sdiff.mp hu).1
    have hh : sorted hw' = sorted hu' := by
      apply Equiv.ext
      intro z
      have hh := congrFun he (e z)
      unfold code at hh
      rw [e.symm_apply_apply] at hh
      exact Fin.ext hh
    exact (paint_sorted hw').symm.trans ((congrArg paint hh).trans (paint_sorted hu'))
  · intro f hf
    obtain ⟨hf',hinj⟩ := mem_filter.mp hf
    obtain ⟨hm,hb⟩ := mem_orders.mp hf'
    have hstrict := hm.strictMono_of_injective hinj
    let r : V → X := fun x ↦ ⟨f x,by
      have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
      have := hb x
      omega⟩
    have hr : Function.Bijective r := by
      refine (Fintype.bijective_iff_injective_and_card r).mpr ⟨?_,?_⟩
      · exact fun _ _ he ↦ hinj (congrArg Fin.val he)
      · exact (Fintype.card_fin _).symm
    let g : Blocks m ≃ X := e.trans (Equiv.ofBijective r hr)
    have horder (x y : Blocks m) (hh : e x < e y) : g x < g y :=
      Fin.lt_def.mpr (hstrict hh)
    have hsorted := sorted_paint g (fun a _ _ h ↦ horder _ _ (hc a h))
    have hw : paint g ∈ accepted X m (demands e) := by
      refine (accepted_criterion e hc (paint_mem g)).mpr ?_
      rw [hsorted]
      exact horder
    refine ⟨paint g,hw,?_⟩
    funext x
    unfold code
    rw [hsorted]
    change f (e (e.symm x)) = f x
    rw [e.apply_symm_apply]

def lowerValue (V : Type) [Fintype V] (m : I → ℕ) (s t d : ℕ) : ℝ :=
  ((Fintype.card V).factorial:ℝ)/(∏ a, ((m a).factorial:ℝ)) * (1-violation s t d)

theorem exact_chain_minimum (e : Blocks m ≃ V) (hc : ChainBoxes e) (hD : (crossPairs e).card = d)
    (hd : 1 ≤ d) (ht : d ≤ t) (hs : t ≤ s) (hpair : LeastPair m s t)
    (hsmall : 16*d ≤ s) (hbudget : 258*d*(Fintype.card I)^2 < s) :
    lowerValue V m s t d ≤ (extensions V:ℝ) ∧
      ((extensions V:ℝ) = lowerValue V m s t d ↔ BestDemand m (demands e) s t d) := by
  let f := e.trans (Fintype.equivFin V)
  have hw : (words (Fin (Fintype.card V)) m).Nonempty := ⟨paint f,paint_mem f⟩
  have he : ((Fintype.card V).factorial:ℝ)/(∏ a, ((m a).factorial:ℝ)) =
      (words (Fin (Fintype.card V)) m).card := by
    have hp : 0 < ∏ a, ((m a).factorial:ℝ) :=
      prod_pos (fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
    apply (div_eq_iff hp.ne').mpr
    have hh := words_factorial f
    rw [Fintype.card_fin] at hh
    exact_mod_cast hh.symm
  rw [lowerValue,he,extensions_by_demands e hc]
  exact missing_minimum (closed_demands e hc) ((demands_card e).trans hD)
    hd ht hs hpair hsmall hbudget hw

#print axioms extensions_by_demands
#print axioms exact_chain_minimum
end
end KiwiLean.P6b.Exact
