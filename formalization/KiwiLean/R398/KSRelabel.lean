import KiwiLean.R398.KSSwitchObservable

/-! # The KS probe estimate with any choice of protected anchors
Relabeling only permutes the actual disorder labels, not the underlying
edge bits or their pairing. Thus the original weighted observable
can use whichever two anchors are geometrically far from the probe. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped BigOperators Classical
noncomputable section

theorem namedMarks_permute {V : Type*} (u : Fin 3 → V) (x : V) (p : Fin 3 ≃ Fin 3) :
    namedMarks (u ∘ p) x = namedMarks u x := by
  funext w
  rw [namedMarks_sum,namedMarks_sum]
  congr 1
  exact Fintype.sum_equiv p (fun i => pointBit ((u ∘ p) i) w)
    (fun i => pointBit (u i) w) (fun _ => rfl)

def permuteFibre {V E : Type*} [Fintype E] {g : HalfGraph V E}
    (u : Fin 3 → V) (x : V) (p : Fin 3 ≃ Fin 3) :
    LoopFibre g (namedMarks u x) ≃ LoopFibre g (namedMarks (u ∘ p) x) :=
  { toFun := fun ξ => ⟨ξ.val,(ξ.property.trans (namedMarks_permute u x p).symm)⟩
    invFun := fun ξ => ⟨ξ.val,(ξ.property.trans (namedMarks_permute u x p))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem permuteGeometry {V E : Type*} [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x : V} (D : MarkGeometry g u x) (p : Fin 3 ≃ Fin 3) :
    MarkGeometry g (u ∘ p) x :=
  { injective := D.injective.comp p.injective
    outside := by rintro ⟨i,eq⟩;exact D.outside ⟨p i,eq⟩
    trivalent := D.trivalent
    anchor_degree := fun i => D.anchor_degree (p i)
    moving_degree := D.moving_degree }

theorem label_reindex {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x : V} (D : MarkGeometry g u x) (p : Fin 3 ≃ Fin 3)
    (ξ : LoopFibre g (namedMarks u x)) :
    p ((permuteGeometry D p).label (permuteFibre u x p ξ))=D.label ξ :=
  D.label_eq_of_reach ξ ((permuteGeometry D p).label_reachable (permuteFibre u x p ξ))

theorem observable_switch_bound_permute {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x y : V} (Dx : MarkGeometry g u x) (Dy : MarkGeometry g u y)
    (P : Probe g x y) (p : Fin 3 ≃ Fin 3) {es : List E} (connect : Route g x (u (p 2)) es)
    {τ : ℂ} (ht : ‖τ‖=1) :
    ‖observable Dx τ - observable Dy τ‖ ≤ 2*twoHitProbability g (u (p 0)) (u (p 1)) P.sites := by
  let L : LoopFibre g (namedMarks u x) ≃ LoopFibre g (namedMarks u y) := moveMarkEquiv P.route
  let Dx' := permuteGeometry Dx p
  let Dy' := permuteGeometry Dy p
  let bad : Finset (LoopFibre g (namedMarks u x)) :=
    Finset.univ.filter fun ξ => Dx.label ξ ≠ Dy.label (L ξ)
  let hit := twoHits g (u (p 0)) (u (p 1)) P.sites
  have hbad (ξ : LoopFibre g (namedMarks u x)) :
      ξ ∈ bad ↔ Dx.label ξ ≠ Dy.label (L ξ) := by simp [bad]
  have hhit (ξ : LoopFibre g (pairMarks (u (p 0)) (u (p 1)))) :
      ξ ∈ hit ↔ InterfaceHit g ξ.val (u (p 0)) P.sites ∧ InterfaceHit g ξ.val (u (p 1)) P.sites := by
    simp [hit,twoHits]
  obtain ⟨encode,inj,henc⟩ := encode_differing_label Dx' Dy' P
  let L' : LoopFibre g (namedMarks (u ∘ p) x) ≃ LoopFibre g (namedMarks (u ∘ p) y) := moveMarkEquiv P.route
  have commute (ξ : LoopFibre g (namedMarks u x)) :
      L' (permuteFibre u x p ξ)=permuteFibre u y p (L ξ) := Subtype.ext rfl
  have differs (ξ : (↑bad : Set (LoopFibre g (namedMarks u x)))) :
      Dx'.label (permuteFibre u x p ξ.val) ≠ Dy'.label (L' (permuteFibre u x p ξ.val)) := by
    rw [commute]
    intro eq
    exact (hbad ξ.val).mp ξ.property ((label_reindex Dx p ξ.val).symm.trans
      ((congrArg (fun c => p c) eq).trans (label_reindex Dy p (L ξ.val))))
  let narrow (ξ : (↑bad : Set (LoopFibre g (namedMarks u x)))) :
      {ζ : LoopFibre g (namedMarks (u ∘ p) x) | Dx'.label ζ ≠ Dy'.label (L' ζ)} :=
    ⟨permuteFibre u x p ξ.val,differs ξ⟩
  let into (ξ : (↑bad : Set (LoopFibre g (namedMarks u x)))) :
      (↑hit : Set (LoopFibre g (pairMarks (u (p 0)) (u (p 1))))) :=
    ⟨encode (narrow ξ),(hhit _).mpr (henc (narrow ξ))⟩
  have turn : LoopFibre g (namedMarks (u ∘ p) x) ≃ LoopFibre g (pairMarks (u (p 0)) (u (p 1))) :=
    dropMarksEquiv connect
  have card : Fintype.card (LoopFibre g (namedMarks u x)) =
      Fintype.card (LoopFibre g (pairMarks (u (p 0)) (u (p 1)))) :=
    Fintype.card_congr ((permuteFibre u x p).trans turn)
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
    exact Subtype.ext ((permuteFibre u x p).injective (congrArg (fun q => q.val) eq))

#print axioms label_reindex
#print axioms observable_switch_bound_permute

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
