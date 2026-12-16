import KiwiLean.R398.KSPartner
import KiwiLean.R398.ObservableCoupling

/-! # The finite KS observable and its path-switching bound
For actual cubic-root partner weights, configuration switching bounds
the observable increment by twice the two-disorder interface-hit probability.
The displayed probabilities are normalized cardinalities of the actual fibres. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped BigOperators Classical
noncomputable section

def partnerWeight (τ : ℂ) (i : Fin 3) : ℂ := τ^(i.val+1)

def observable {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x : V} (D : MarkGeometry g u x) (τ : ℂ) : ℂ :=
  KiwiLean.R398.uniformObservable (fun ξ => partnerWeight τ (D.label ξ))

def twoHits {V E : Type*} [Fintype E] (g : HalfGraph V E) (u v : V) (A : Set V) :
    Finset (LoopFibre g (pairMarks u v)) :=
  Finset.univ.filter fun ξ => InterfaceHit g ξ.val u A ∧ InterfaceHit g ξ.val v A

def twoHitProbability {V E : Type*} [Fintype E] (g : HalfGraph V E) (u v : V) (A : Set V) : ℝ :=
  ((twoHits g u v A).card : ℝ)/(Fintype.card (LoopFibre g (pairMarks u v)) : ℝ)

theorem observable_norm_le {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x : V} (D : MarkGeometry g u x) {τ : ℂ} (ht : ‖τ‖=1) :
    ‖observable D τ‖ ≤ 1 := by
  rw [observable,KiwiLean.R398.uniformObservable,norm_div,Complex.norm_natCast]
  by_cases n : Fintype.card (LoopFibre g (namedMarks u x))=0
  · rw [n,Nat.cast_zero,div_zero]
    norm_num
  have pos : 0 < (Fintype.card (LoopFibre g (namedMarks u x)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero n)
  apply (div_le_iff₀ pos).mpr
  calc
    ‖∑ ξ, partnerWeight τ (D.label ξ)‖ ≤ ∑ ξ, ‖partnerWeight τ (D.label ξ)‖ :=
      norm_sum_le _ _
    _ = _ := by simp [partnerWeight,norm_pow,ht]

theorem observable_switch_bound {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x y : V} (Dx : MarkGeometry g u x) (Dy : MarkGeometry g u y)
    (P : Probe g x y) {es : List E} (connect : Route g x (u 2) es)
    {τ : ℂ} (ht : ‖τ‖=1) :
    ‖observable Dx τ - observable Dy τ‖ ≤ 2*twoHitProbability g (u 0) (u 1) P.sites := by
  let L : LoopFibre g (namedMarks u x) ≃ LoopFibre g (namedMarks u y) := moveMarkEquiv P.route
  let bad : Finset (LoopFibre g (namedMarks u x)) :=
    Finset.univ.filter fun ξ => Dx.label ξ ≠ Dy.label (L ξ)
  let hit := twoHits g (u 0) (u 1) P.sites
  have hbad (ξ : LoopFibre g (namedMarks u x)) :
      ξ ∈ bad ↔ Dx.label ξ ≠ Dy.label (L ξ) := by simp [bad]
  have hhit (ξ : LoopFibre g (pairMarks (u 0) (u 1))) :
      ξ ∈ hit ↔ InterfaceHit g ξ.val (u 0) P.sites ∧ InterfaceHit g ξ.val (u 1) P.sites := by
    simp [hit,twoHits]
  obtain ⟨encode,inj,henc⟩ := encode_differing_label Dx Dy P
  let narrow (ξ : (↑bad : Set (LoopFibre g (namedMarks u x)))) :
      {ζ : LoopFibre g (namedMarks u x) | Dx.label ζ ≠ Dy.label (L ζ)} :=
    ⟨ξ.val,(hbad ξ.val).mp ξ.property⟩
  let into (ξ : (↑bad : Set (LoopFibre g (namedMarks u x)))) :
      (↑hit : Set (LoopFibre g (pairMarks (u 0) (u 1)))) :=
    ⟨encode (narrow ξ),(hhit _).mpr (henc (narrow ξ))⟩
  have card : Fintype.card (LoopFibre g (namedMarks u x)) =
      Fintype.card (LoopFibre g (pairMarks (u 0) (u 1))) :=
    Fintype.card_congr (dropMarksEquiv connect)
  unfold observable twoHitProbability
  rw [← mul_div_assoc]
  refine KiwiLean.R398.norm_uniformObservable_sub_le_of_encode L _ _ bad hit
    (fun ξ => by simp [partnerWeight,norm_pow,ht])
    (fun ξ => by simp [partnerWeight,norm_pow,ht]) ?_ card into ?_
  · intro ξ good
    have same : Dx.label ξ = Dy.label (L ξ) := by
      by_contra ne
      exact good ((hbad ξ).mpr ne)
    exact congrArg (partnerWeight τ) same
  · intro ξ ζ h
    have eq := inj (congrArg (fun q => q.val) h)
    exact Subtype.ext (congrArg (fun q => q.val) eq)

#print axioms observable_norm_le
#print axioms observable_switch_bound

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
