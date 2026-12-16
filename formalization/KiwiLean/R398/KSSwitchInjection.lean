import KiwiLean.R398.KSFirstHit

/-! The finite four-disorder to two-disorder switching injection.
The toggle route is chosen from the two protected first-hit
prefixes alone. Both ordered prefixes are recoverable in the
image, so equal images force equal toggle routes and equal sources. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped Classical
noncomputable section

@[ext]
structure PrefixRecord (V E : Type*) where
  leftEnd : V
  leftPath : List E
  rightEnd : V
  rightPath : List E

def AvoidRoute {V E : Type*} (g : HalfGraph V E) (x c : V) (β : PrefixRecord V E) : Prop :=
  ∃ q : List E, Route g x c q ∧ (∀ e ∈ β.leftPath, e ∉ q) ∧ (∀ e ∈ β.rightPath, e ∉ q)

def avoidChoice {V E : Type*} (g : HalfGraph V E) (x c : V) (β : PrefixRecord V E) : List E :=
  if h : AvoidRoute g x c β then Classical.choose h else []

theorem avoidChoice_spec {V E : Type*} {g : HalfGraph V E} {x c : V} {β : PrefixRecord V E}
    (h : AvoidRoute g x c β) :
    Route g x c (avoidChoice g x c β) ∧
      (∀ e ∈ β.leftPath, e ∉ avoidChoice g x c β) ∧
      (∀ e ∈ β.rightPath, e ∉ avoidChoice g x c β) := by
  simp only [avoidChoice,dite_eq_left h]
  exact Classical.choose_spec h

structure SwitchData {V E : Type*} (g : HalfGraph V E) (A : Set V)
    (u v c x : V) (σ : E → ZMod 2) where
  record : PrefixRecord V E
  left : FirstHit g σ A none u record.leftEnd record.leftPath
  right : FirstHit g σ A none v record.rightEnd record.rightPath
  avoids : AvoidRoute g x c record

def InterfaceHit {V E : Type*} (g : HalfGraph V E) (σ : E → ZMod 2) (u : V) (A : Set V) : Prop :=
  ∃ t ∈ A, (g.selected σ).Reachable u t

theorem twoMark_degrees {V E : Type*} [Fintype E] {g : HalfGraph V E}
    (host : ∀ w, g.hostDegree w ≤ 3) {u v : V} (uv : u ≠ v)
    (hu : g.hostDegree u ≤ 2) (hv : g.hostDegree v ≤ 2) (η : LoopFibre g (pairMarks u v)) :
    (∀ w, g.selectedDegree η.val w ≤ 2) ∧
      g.selectedDegree η.val u = 1 ∧ g.selectedDegree η.val v = 1 := by
  have bu : g.boundary η.val u = 1 := by
    simpa [pairMarks,pointBit,uv] using congrFun η.property u
  have bv : g.boundary η.val v = 1 := by
    simpa [pairMarks,pointBit,uv.symm] using congrFun η.property v
  have one₀ := g.marked_degree hu bu
  have one₁ := g.marked_degree hv bv
  refine ⟨?_,one₀,one₁⟩
  intro w
  by_cases wu : w=u
  · rw [wu,one₀]
    decide
  by_cases wv : w=v
  · rw [wv,one₁]
    decide
  have bw : g.boundary η.val w = 0 := by
    simpa [pairMarks,pointBit,wu,wv] using congrFun η.property w
  exact g.unmarked_degree (host w) bw

/-- The avoid-route exists if the third disorder has a first-hit
prefix disjoint from the two protected prefixes, and the test path
can be followed inside its own vertex set. -/
theorem avoidRoute_of_third_prefix {V E : Type*} {g : HalfGraph V E}
    {σ : E → ZMod 2} {A : Set V} {u v c x t : V} {β : PrefixRecord V E}
    (left : FirstHit g σ A none u β.leftEnd β.leftPath)
    (right : FirstHit g σ A none v β.rightEnd β.rightPath)
    {p : List E} (third : FirstHit g σ A none c t p)
    (d₀ : ∀ e ∈ β.leftPath, e ∉ p) (d₁ : ∀ e ∈ β.rightPath, e ∉ p)
    (inside : ∀ s ∈ A, ∃ q : List E, Route g x s q ∧
      ∀ e ∈ q, g.left e ∈ A ∧ g.right e ∈ A) :
    AvoidRoute g x c β := by
  obtain ⟨q,hq,pairs⟩ := inside t third.target_mem
  refine ⟨q++p.reverse,hq.append third.route.reverse,?_,?_⟩
  · intro e he hm
    rcases List.mem_append.mp hm with hm|hm
    · exact left.edge_not_inside he (pairs e hm)
    · exact d₀ e he (List.mem_reverse.mp hm)
  · intro e he hm
    rcases List.mem_append.mp hm with hm|hm
    · exact right.edge_not_inside he (pairs e hm)
    · exact d₁ e he (List.mem_reverse.mp hm)

/-- Actual injection on the bad event, not an injection on the whole
four-mark fibre. Exterior geometry and the choice of a particular
probe only enter through the displayed first-hit and route witnesses. -/
theorem exists_switch_encode {V E : Type*} [Fintype E] {g : HalfGraph V E}
    (host : ∀ w, g.hostDegree w ≤ 3) {u v c x : V} (uv : u ≠ v)
    (hu : g.hostDegree u ≤ 2) (hv : g.hostDegree v ≤ 2) (A : Set V)
    (bad : Set (LoopFibre g (fourMarks u v c x)))
    (data : ∀ ξ ∈ bad, Nonempty (SwitchData g A u v c x ξ.val)) :
    ∃ encode : bad → LoopFibre g (pairMarks u v), Function.Injective encode ∧
      ∀ ξ, InterfaceHit g (encode ξ).val u A ∧ InterfaceHit g (encode ξ).val v A := by
  let pick (ξ : bad) : SwitchData g A u v c x ξ.val.val :=
    Classical.choice (data ξ.val ξ.property)
  let q (ξ : bad) := avoidChoice g x c (pick ξ).record
  have route (ξ : bad) : Route g x c (q ξ) := (avoidChoice_spec (pick ξ).avoids).1
  let encode (ξ : bad) : LoopFibre g (pairMarks u v) := dropMarksEquiv (route ξ) ξ.val
  have evalue (ξ : bad) : (encode ξ).val = ξ.val.val+routeWire (q ξ) := rfl
  have left (ξ : bad) :
      FirstHit g (encode ξ).val A none u (pick ξ).record.leftEnd (pick ξ).record.leftPath :=
    (pick ξ).left.transfer_toggle (q ξ) (avoidChoice_spec (pick ξ).avoids).2.1
  have right (ξ : bad) :
      FirstHit g (encode ξ).val A none v (pick ξ).record.rightEnd (pick ξ).record.rightPath :=
    (pick ξ).right.transfer_toggle (q ξ) (avoidChoice_spec (pick ξ).avoids).2.2
  refine ⟨encode,?_,fun ξ => ⟨⟨_,(left ξ).target_mem,(left ξ).reachable⟩,
    ⟨_,(right ξ).target_mem,(right ξ).reachable⟩⟩⟩
  intro ξ ψ same
  obtain ⟨deg,d₀,d₁⟩ := twoMark_degrees host uv hu hv (encode ξ)
  have lψ : FirstHit g (encode ξ).val A none u (pick ψ).record.leftEnd (pick ψ).record.leftPath := by
    rw [same]
    exact left ψ
  have rψ : FirstHit g (encode ξ).val A none v (pick ψ).record.rightEnd (pick ψ).record.rightPath := by
    rw [same]
    exact right ψ
  have l := (left ξ).unique lψ deg (show g.PreviousOK (encode ξ).val u none from d₀.le)
  have r := (right ξ).unique rψ deg (show g.PreviousOK (encode ξ).val v none from d₁.le)
  have records := PrefixRecord.ext l.1 l.2 r.1 r.2
  have eq : q ξ = q ψ := congrArg (avoidChoice g x c) records
  have bit_eq := congrArg Subtype.val same
  rw [evalue,evalue,eq] at bit_eq
  exact Subtype.ext (Subtype.ext (add_right_cancel bit_eq))

theorem switch_count_le_interfaceHit {V E : Type*} [Fintype E] {g : HalfGraph V E}
    (host : ∀ w, g.hostDegree w ≤ 3) {u v c x : V} (uv : u ≠ v)
    (hu : g.hostDegree u ≤ 2) (hv : g.hostDegree v ≤ 2) (A : Set V)
    (bad : Set (LoopFibre g (fourMarks u v c x)))
    (data : ∀ ξ ∈ bad, Nonempty (SwitchData g A u v c x ξ.val)) :
    Fintype.card bad ≤ Fintype.card {η : LoopFibre g (pairMarks u v) |
      InterfaceHit g η.val u A ∧ InterfaceHit g η.val v A} := by
  obtain ⟨encode,inj,hit⟩ := exists_switch_encode host uv hu hv A bad data
  exact Fintype.card_le_of_injective (fun ξ => ⟨encode ξ,hit ξ⟩)
    (fun _ _ h => inj (congrArg Subtype.val h))

#print axioms avoidRoute_of_third_prefix
#print axioms exists_switch_encode
#print axioms switch_count_le_interfaceHit

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS

