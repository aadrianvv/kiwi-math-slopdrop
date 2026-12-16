import KiwiLean.R398.KSHexObservable
import KiwiLean.R398.KSHexProbability
import KiwiLean.R398.CardySCSides

/-! # Exact four-mark matching and boundary value calculation
A forbidden crossing pairing is the only combinatorial obstruction
to the side-line condition. At the fourth mark the coefficient of
the cube-root interval is the literal site-law mass of the label
event. A geometric identification of that event with the quad
crossing remains explicit in the final adapter. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set MeasureTheory KiwiLean.R404.Triangular
open scoped ENNReal BigOperators Classical
noncomputable section

theorem other_anchors_pair {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x : V} (D : MarkGeometry g u x) (ξ : LoopFibre g (namedMarks u x))
    {i j : Fin 3} (ij : i≠j) (iOff : i≠D.label ξ) (jOff : j≠D.label ξ) :
    (g.selected ξ.val).Reachable (u i) (u j) := by
  obtain ⟨w,⟨ne,odd,r⟩,_⟩ := D.unique_partner ξ (u i) (D.anchor_marked ξ i)
  rcases (D.mark_iff ξ w).mp odd with ⟨k,rfl⟩|eq
  · have ki : k≠i := fun h => ne (congrArg u h)
    have kl : k≠D.label ξ := by
      intro h
      have p := D.label_reachable ξ
      rw [← h] at p
      have q := (D.unique_partner ξ (u k) (D.anchor_marked ξ k)).unique
        ⟨ne.symm,D.anchor_marked ξ i,r.symm⟩
        ⟨D.move_ne_anchor k,D.moving_marked ξ,p.symm⟩
      exact D.move_ne_anchor i q.symm
    have same : k=j := by
      apply Fin.ext
      have a : k.val≠i.val := fun e => ki (Fin.ext e)
      have b : k.val≠(D.label ξ).val := fun e => kl (Fin.ext e)
      have c : j.val≠i.val := fun e => ij (Fin.ext e.symm)
      have d : j.val≠(D.label ξ).val := fun e => jOff (Fin.ext e)
      have e : i.val≠(D.label ξ).val := fun e => iOff (Fin.ext e)
      omega
    rwa [same] at r
  · rw [eq] at r
    exact (iOff (D.label_eq_of_reach ξ r.symm)).elim

def uniformLabel {X : Type*} [Fintype X] (q : X → Prop) : ℝ :=
  ((Finset.univ.filter q).card : ℝ)/(Fintype.card X : ℝ)

theorem uniform_two_values {X : Type*} [Fintype X] [Nonempty X]
    (q : X → Prop) (a b : ℂ) :
    KiwiLean.R398.uniformObservable (fun x => if q x then a else b) =
      b + (uniformLabel q : ℂ)*(a-b) := by
  let s : Finset X := Finset.univ.filter q
  have point (x : X) : (if q x then a else b) = b+(if q x then a-b else 0) := by
    by_cases h : q x <;> simp [h]
  have card : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have count : (∑ x : X, if q x then a-b else 0) = (s.card:ℂ)*(a-b) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const,nsmul_eq_mul]
  simp only [KiwiLean.R398.uniformObservable,point,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,count,uniformLabel,Complex.ofReal_div,Complex.ofReal_natCast]
  change ((Fintype.card X : ℂ)*b+(s.card:ℂ)*(a-b)) / (Fintype.card X : ℂ) =
    b+(s.card:ℂ)/(Fintype.card X : ℂ)*(a-b)
  field_simp

theorem observable_boundary_binary {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x : V} (D : MarkGeometry g u x)
    [Nonempty (LoopFibre g (namedMarks u x))] {i j : Fin 3}
    (allowed : ∀ ξ, D.label ξ=i ∨ D.label ξ=j) (τ : ℂ) :
    observable D τ = partnerWeight τ j + (uniformLabel (fun ξ => D.label ξ=i) : ℂ) *
      (partnerWeight τ i-partnerWeight τ j) := by
  unfold observable
  have eq (ξ : LoopFibre g (namedMarks u x)) :
      partnerWeight τ (D.label ξ) = if D.label ξ=i then partnerWeight τ i else partnerWeight τ j := by
    by_cases h : D.label ξ=i
    · simp [h]
    · rw [ite_eq_right h,(allowed ξ).resolve_left h]
  calc
    _ = KiwiLean.R398.uniformObservable (fun ξ =>
        @ite ℂ (D.label ξ=i) (Classical.propDecidable _) (partnerWeight τ i) (partnerWeight τ j)) := by
      congr 1
      funext ξ
      rw [eq ξ]
      by_cases good : D.label ξ=i
      · simp only [ite_eq_left good]
      · simp only [ite_eq_right good]
    _ = _ := uniform_two_values _ _ _

namespace Hex

variable {V : Set Site} [Finite V] (A : Anchors V)

theorem F_side_of_forbidden {m : Mid} (h : A.Good m)
    (e : (V → ZMod 2) ≃ LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1)))
    (i : Fin 3) (off : ∀ ξ, (A.geometry h).label ξ ≠ i+1) :
    ∃ r : ℝ, A.F (point m)=SC.side i.val r := by
  let : Nonempty (LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1))) := ⟨e 0⟩
  have allowed (ξ : LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1))) :
      (A.geometry h).label ξ=i ∨ (A.geometry h).label ξ=i+2 := by
    have no := off ξ
    generalize (A.geometry h).label ξ = j at no ⊢
    fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl |
      exact (no rfl).elim
  rw [A.F_value h,observable_boundary_binary (A.geometry h) allowed]
  refine ⟨uniformLabel (fun ξ => (A.geometry h).label ξ=i),?_⟩
  have prev : partnerWeight SC.τ (i+2)=SC.τ^i.val := by
    fin_cases i <;> norm_num [partnerWeight,SC.tau_cube]
  rw [prev,partnerWeight,pow_succ,SC.side]
  ring

theorem uniformLabel_eq_critical {marks : Vertex V → ZMod 2}
    (e : (V → ZMod 2) ≃ LoopFibre (graph V) marks) (q : LoopFibre (graph V) marks → Prop) :
    uniformLabel q = (siteLaw critical).real {ω | q (loopRead e ω)} := by
  rw [show {ω | q (loopRead e ω)} = loopRead e ⁻¹' {ξ | q ξ} from rfl,critical_loop_ncard]
  have eq : (↑(Finset.univ.filter q) : Set (LoopFibre (graph V) marks)) = {ξ | q ξ} := by
    ext x; simp
  rw [← eq,Set.ncard_coe_finset]
  rfl

theorem F_fourth_of_crossing {m : Mid} (h : A.Good m)
    (e : (V → ZMod 2) ≃ LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1)))
    (crossing : Set Config) (no : ∀ ξ, (A.geometry h).label ξ ≠ 1)
    (links : ∀ ω, (A.geometry h).label (loopRead e ω)=0 ↔ ω∈crossing) :
    A.F (point m) = 1+((siteLaw critical).real crossing : ℂ)*(SC.τ-1) := by
  let : Nonempty (LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1))) := ⟨e 0⟩
  have allowed (ξ : LoopFibre (graph V) (namedMarks A.vertex (middleVertex h.1))) :
      (A.geometry h).label ξ=0 ∨ (A.geometry h).label ξ=2 := by
    have off := no ξ
    generalize (A.geometry h).label ξ = j at off ⊢
    fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (off rfl).elim
  rw [A.F_value h,observable_boundary_binary (A.geometry h) allowed,uniformLabel_eq_critical e]
  have event : {ω | (A.geometry h).label (loopRead e ω)=0}=crossing := Set.ext links
  rw [event]
  norm_num [partnerWeight,SC.tau_cube]

#print axioms other_anchors_pair
#print axioms F_side_of_forbidden
#print axioms F_fourth_of_crossing

end Hex
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
