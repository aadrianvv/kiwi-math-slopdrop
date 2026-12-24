import KiwiLean.S0047.EnlargedLocalPair

/-! A usable form of the twisted test in the explicit all-index proof. A
selected allocation is allowed a *span* of actual polytabloid pairs; in the
crossed case the Ferrers confinement kills each coefficient, and in the
contained case genuine bottom alternation clashes with the top row bound.
One ordinary target vector in the resulting space implies both actual
multiplicities on the transposed partition. No target-transpose invariance
of the separated signs is asserted. -/
namespace KiwiLean.S0047.Allocation
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction
open scoped TensorProduct
variable {n : ℕ} {μ : YoungDiagram}
variable (a : Tableau n μ) (J : (spechtRep a).Equiv (signTwist (spechtRep a)))

/-- Two tableaux in an allocated atom need not agree. For this directional
pairing it suffices to control bottom labels in the first, top in the second. -/
def packetSpace (k:ℕ) (B T : Set (Fin n)) : Submodule ℂ (Sq a) :=
  Submodule.span ℂ {z | ∃s t : Tableau n μ, z=atom a s t ∧
    (∀ i∈B, μ.colLen (s i).val.2≤k) ∧ (∀i∉T,k≤(t i).val.2)}

theorem packet_crossed (self:μ.transpose=μ) (k:ℕ) {B T B' T' : Set (Fin n)}
    (z y : Sq a) (hz:z∈packetSpace a k B T) (hy:y∈packetSpace a k B' T')
    (i:Fin n) (ib:i∈B) (out:i∉T') : mixed a J z y=0 :=by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s,t,rfl,lo,_⟩:=hz
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u,v,rfl,_,hi⟩:=hy
      exact allocation_block_zero self a s t u v J (Or.inl ⟨i,k,lo i ib,hi i out⟩)
    | zero => exact mixed_zero_r a J _
    | add x y _ _ h1 h2 => rw [mixed_add_r,h1,h2,add_zero]
    | smul c x _ h => rw [mixed_smul_r,h,mul_zero]
  | zero => exact mixed_zero_l a J _
  | add x y _ _ h1 h2 => rw [mixed_add_l,h1,h2,add_zero]
  | smul c x _ h => rw [mixed_smul_l,h,mul_zero]

def selected (k h:ℕ) (z:Sq a) : Prop :=
  ∃ (B T : Set (Fin n)) (u:Fin h ↪ Fin n), Set.range u⊆B ∧ z∈packetSpace a k B T ∧
    (∀i j,i≠j→sqRep a (Equiv.swap (u i) (u j)) z= -z) ∧
    (∀ v:Fin h ↪ Fin n,Set.range v⊆T→z∈low a v)

def selectedSpan (k h : ℕ) := Submodule.span ℂ {z | selected a k h z}

theorem selected_pair_zero (self:μ.transpose=μ) (k h:ℕ) (z y:Sq a)
    (hz:z∈selectedSpan a k h) (hy:y∈selectedSpan a k h) : mixed a J z y=0 :=by
  classical
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨B,T,u,bu,zp,anti,_⟩:=hz
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨B',T',_,_,yp,_,lower⟩:=hy
      by_cases cover:Set.range u⊆T'
      · exact mixed_low a J u z y anti (lower u cover)
      · obtain ⟨i,inU,out⟩ : ∃i,i∈Set.range u ∧ i∉T' := by
          by_contra hn;push Not at hn;exact cover hn
        exact packet_crossed a J self k z y zp yp i (bu inU) out
    | zero => exact mixed_zero_r a J _
    | add x y _ _ h1 h2 => rw [mixed_add_r,h1,h2,add_zero]
    | smul c x _ h => rw [mixed_smul_r,h,mul_zero]
  | zero => exact mixed_zero_l a J _
  | add x y _ _ h1 h2 => rw [mixed_add_l,h1,h2,add_zero]
  | smul c x _ h => rw [mixed_smul_l,h,mul_zero]

private def selfFunctional (x : Sq a) : Module.Dual ℂ (Sq a) where
  toFun := fun y=>dotProduct (spechtTensorMap a a y) (star (spechtTensorMap a a x))
  map_add' _ _ := by rw [map_add,add_dotProduct]
  map_smul' c _ := by rw [map_smul,smul_dotProduct];rfl

/-- Only one nonzero vector in the ordinary image is required in the packet
span. This conclusion is about genuine flip eigenmodules of a transposed target. -/
theorem transposed_both_of_packets (self:μ.transpose=μ) (k h : ℕ) {ν : YoungDiagram}
    (t:Tableau n ν) (f:Representation.IntertwiningMap (spechtRep t) (sqRep a))
    (x:Specht t) (nonzero:f x ≠ 0) (mem:f x ∈ selectedSpan a k h) :
    ∀p:Bool,0<signedMultiplicity a (transposeTableau t) p :=by
  let J:=actualSignTwist self a
  let z:=leftSignTwist (spechtRep a) J (f x)
  refine transposed_both_of_separated a t J f x (selfFunctional a z) ?_ (selected_pair_zero a J self k h _ _ mem mem)
  change dotProduct (spechtTensorMap a a z) (star (spechtTensorMap a a z))≠0
  let : PartialOrder ℂ := RCLike.toPartialOrder
  let : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  intro zero;apply nonzero
  have H:=dotProduct_self_star_eq_zero.mp zero
  have Z:=spechtTensorMap_injective a a (H.trans (map_zero (spechtTensorMap a a)).symm)
  exact (leftSignTwist (spechtRep a) J).injective (Z.trans (leftSignTwist (spechtRep a) J).map_zero.symm)

#print axioms selected_pair_zero
#print axioms transposed_both_of_packets
end
end KiwiLean.S0047.Allocation
