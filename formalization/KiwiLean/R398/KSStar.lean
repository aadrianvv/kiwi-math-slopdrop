import KiwiLean.R398.KSSwitchObservable

/-! # Exact three-way star toggles and cube-root cancellation
The three actual disorder fibres are put into triples by toggling
the length-two walks through the star. Constant partner patterns
and cyclic three-through partner patterns cancel separately.
The partner classification is kept explicit here. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped BigOperators Classical
noncomputable section

structure Star {V E : Type*} (g : HalfGraph V E) (v : V) (m : Fin 3 → V) where
  wire : Fin 3 → E
  wire_injective : Function.Injective wire
  joins : ∀ i, g.Joins (wire i) v (m i)
  exhausted : ∀ e, g.Incident v e → ∃ i, e=wire i
  midpoint_injective : Function.Injective m

namespace Star

variable {V E : Type*} [Fintype E] {g : HalfGraph V E}
    {v : V} {m : Fin 3 → V} (S : Star g v m)

omit [Fintype E] in
theorem route (i j : Fin 3) : Route g (m i) (m j) [S.wire i,S.wire j] :=
  Route.cons (g.joins_symm (S.joins i)) (Route.cons (S.joins j) (Route.nil _))

def changeMark (u : Fin 3 → V) (i j : Fin 3) :
    LoopFibre g (namedMarks u (m i)) ≃ LoopFibre g (namedMarks u (m j)) :=
  moveMarkEquiv (S.route i j)

theorem changeMark_bits (u : Fin 3 → V) (i j : Fin 3) (ξ : LoopFibre g (namedMarks u (m i))) :
    (S.changeMark u i j ξ).val = ξ.val+edgeBit (S.wire i)+edgeBit (S.wire j) := by
  change ξ.val+routeWire [S.wire i,S.wire j] = _
  simp [routeWire,add_assoc]

theorem changeMark_same_outside (u : Fin 3 → V) (i j : Fin 3)
    (ξ : LoopFibre g (namedMarks u (m i))) {e : E} (outside : ∀ k, e≠S.wire k) :
    (S.changeMark u i j ξ).val e=ξ.val e := by
  rw [changeMark_bits]
  simp [edgeBit,outside]

end Star

/-- Only the constant and cyclic patterns can occur for the
three switched partners in the planar star. -/
def CancellingLabels (label : Fin 3 → Fin 3) : Prop :=
  (∃ j, ∀ i, label i=j) ∨ ∃ s : Fin 3, ∀ i, label i=i+s

theorem cubeRoot_weight_sum {τ : ℂ} (ht : τ^3=1) (hs : 1+τ+τ^2=0) :
    (∑ i : Fin 3,partnerWeight τ i)=0 := by
  simp only [Fin.sum_univ_three,partnerWeight]
  norm_num [ht]
  linear_combination hs

theorem cubeRoot_weight_cancel {τ : ℂ} (ht : τ^3=1) (hs : 1+τ+τ^2=0)
    {label : Fin 3 → Fin 3} (h : CancellingLabels label) :
    (∑ i : Fin 3, partnerWeight τ i * partnerWeight τ (label i))=0 := by
  rcases h with ⟨j,h⟩|⟨s,h⟩
  · simp only [h,← Finset.sum_mul,cubeRoot_weight_sum ht hs,zero_mul]
  · have h4 : τ^4=τ := by
      rw [show (4:ℕ)=3+1 from rfl,pow_add,ht,one_mul,pow_one]
    fin_cases s <;> simp only [h,Fin.sum_univ_three,partnerWeight] <;> norm_num [ht] <;>
      first
      | linear_combination hs + h4
      | linear_combination hs
      | linear_combination hs + ht

theorem star_observable_cancel {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {v : V} {m : Fin 3 → V} (S : Star g v m) {u : Fin 3 → V}
    (G : ∀ i, MarkGeometry g u (m i)) {τ : ℂ} (ht : τ^3=1) (hs : 1+τ+τ^2=0)
    (classify : ∀ ξ : LoopFibre g (namedMarks u (m 0)),
       CancellingLabels (fun i => (G i).label (S.changeMark u 0 i ξ))) :
    (∑ i : Fin 3, partnerWeight τ i * observable (G i) τ)=0 := by
  have normalize (i : Fin 3) :
      observable (G i) τ = KiwiLean.R398.uniformObservable (fun ξ => partnerWeight τ
        ((G i).label (S.changeMark u 0 i ξ))) := by
    unfold observable KiwiLean.R398.uniformObservable
    have e := S.changeMark u 0 i
    rw [Fintype.card_congr e]
    congr 1
    symm
    exact Fintype.sum_equiv (S.changeMark u 0 i)
      (fun ξ => partnerWeight τ ((G i).label (S.changeMark u 0 i ξ)))
      (fun θ => partnerWeight τ ((G i).label θ)) (fun _ => rfl)
  simp_rw [normalize,KiwiLean.R398.uniformObservable,← mul_div_assoc,Finset.mul_sum]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp only [cubeRoot_weight_cancel ht hs (classify _),Finset.sum_const_zero,zero_div]

#print axioms Star.changeMark_same_outside
#print axioms cubeRoot_weight_cancel
#print axioms star_observable_cancel

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
