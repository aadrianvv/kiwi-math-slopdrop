import KiwiLean.R404.ShortcutArcClock
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-! R404 SHORTCUTS §4: the scalar clock is normalized to the unit
interval; its closed-quotient property factors the original path
through a continuous injective Jordan arc with identical image. -/

noncomputable section

open Set Filter Function TopologicalSpace
open scoped Topology

namespace KiwiLean.R404

structure ShortcutArcParam {T X : Type*} [Preorder T] [OrderBot T] [OrderTop T]
    [TopologicalSpace T] [TopologicalSpace X] (g : T → X) where
  arc : C(unitInterval, X)
  injective : Injective arc
  parameter : C(T, unitInterval)
  monotone : Monotone parameter
  surjective : Surjective parameter
  initial : parameter ⊥ = 0
  terminal : parameter ⊤ = 1
  eval : ∀ t, arc (parameter t) = g t

theorem ShortcutArcParam.range_eq {T X : Type*} [Preorder T] [OrderBot T] [OrderTop T]
    [TopologicalSpace T] [TopologicalSpace X] {g : T → X} (A : ShortcutArcParam g) :
    range A.arc = range g := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨t,rfl⟩ := A.surjective u
    exact ⟨t,(A.eval t).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨_,A.eval t⟩

theorem exists_shortcutArcParam {T X : Type*}
    [LinearOrder T] [OrderBot T] [OrderTop T] [TopologicalSpace T] [OrderTopology T]
    [CompactSpace T] [PreconnectedSpace T] [MetricSpace X] [SeparableSpace X]
    (g : T → X) (hg : Continuous g) (hEnds : g ⊥ ≠ g ⊤)
    (hFiber : ∀ {s t u : T}, g s = g t → s ≤ u → u ≤ t → g u = g s) :
    Nonempty (ShortcutArcParam g) := by
  let : Nonempty X := ⟨g ⊥⟩
  let z := denseSeq X
  have hz : DenseRange z := denseRange_denseSeq X
  let f := shortcutClock g z
  have hC : Continuous f := continuous_shortcutClock hg z
  have hMon : Monotone f := monotone_shortcutClock g z
  have hEq (s t : T) : f s = f t ↔ g s = g t := shortcutClock_eq_iff hg hz hFiber s t
  have hGap : f ⊥ < f ⊤ := lt_of_le_of_ne (hMon bot_le) (hEnds.imp (hEq _ _).1)
  let d := f ⊤-f ⊥
  have hd : 0 < d := sub_pos.mpr hGap
  let F (t : T) : ℝ := (f t-f ⊥)/d
  have hF : Continuous F := (hC.sub continuous_const).div_const d
  have hF₀ : F ⊥ = 0 := by simp [F]
  have hF₁ : F ⊤ = 1 := div_self hd.ne'
  have hMono : Monotone F := fun s t h =>
    div_le_div_of_nonneg_right (sub_le_sub_right (hMon h) _) hd.le
  let P (t : T) : unitInterval :=
    ⟨F t, hF₀ ▸ hMono bot_le, hF₁ ▸ hMono le_top⟩
  have hPC : Continuous P := hF.subtype_mk _
  have hPM : Monotone P := hMono
  have hP₀ : P ⊥ = 0 := Subtype.ext hF₀
  have hP₁ : P ⊤ = 1 := Subtype.ext hF₁
  have hPS : Surjective P := by
    intro v
    obtain ⟨t,ht⟩ := intermediate_value_univ (⊥ : T) ⊤ hF
      (show v.val ∈ Icc (F ⊥) (F ⊤) by rw [hF₀,hF₁]; exact v.property)
    exact ⟨t,Subtype.ext ht⟩
  have hPE (s t : T) : P s = P t ↔ g s = g t := by
    rw [← hEq s t]
    constructor
    · intro h
      have hh : (f s-f ⊥)/d = (f t-f ⊥)/d := congrArg Subtype.val h
      exact sub_left_inj.mp ((div_left_inj' hd.ne').mp hh)
    · intro h
      apply Subtype.ext
      change (f s-f ⊥)/d = (f t-f ⊥)/d
      rw [h]
  let r (v : unitInterval) : T := (hPS v).choose
  have hr (v : unitInterval) : P (r v) = v := (hPS v).choose_spec
  let e (v : unitInterval) : X := g (r v)
  have he (t : T) : e (P t) = g t := (hPE _ _).mp (hr (P t))
  have hEC : Continuous e :=
    (hPC.isClosedMap.isQuotientMap hPC hPS).continuous_iff.mpr (show Continuous (e ∘ P) by
      rw [show e ∘ P = g from funext he]
      exact hg)
  have hEI : Injective e := by
    intro x y heq
    have H := (hPE (r x) (r y)).mpr heq
    simpa only [hr] using H
  exact ⟨⟨⟨e,hEC⟩,hEI,⟨P,hPC⟩,hPM,hPS,hP₀,hP₁,he⟩⟩

#print axioms exists_shortcutArcParam

end KiwiLean.R404
