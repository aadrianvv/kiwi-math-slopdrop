import KiwiLean.R400.FixedSchifferTorusReadout
import Mathlib.Tactic.FinCases

/-!
# Actual periodic profile of a continuous rectangular coefficient

Opposite sides agree, so the function descends under the exact
quotient of the product of two closed intervals onto the unit
two-torus. We use representatives in the half-open interval to
define it, and prove it agrees on the entire closed rectangle,
including its joined sides. The sup-norm bound survives unchanged.
-/

namespace KiwiLean.R400.FixedSchifferPeriodize

open Set Complex Filter Topology Function
open FixedSchifferTorusReadout
noncomputable section

abbrev Cell (a : ℝ) := Icc a (a+1)

def torusClass (x y : ℝ) : UnitAddTorus (Fin 2) :=
  Fin.cons (x:UnitAddCircle) (Fin.cons (y:UnitAddCircle) Fin.elim0)

def representative (a : ℝ) (w : UnitAddCircle) : ℝ :=
  AddCircle.equivIoc (1:ℝ) a w

def MatchingSides (a : ℝ) (f : ℝ→ℝ→ℂ) : Prop :=
  (∀ y, f a y=f (a+1) y) ∧ (∀ x, f x a=f x (a+1))

def profile (a : ℝ) (f : ℝ→ℝ→ℂ) (w : UnitAddTorus (Fin 2)) : ℂ :=
  f (representative a (w 0)) (representative a (w 1))

private theorem rep_mem (a : ℝ) (w : UnitAddCircle) : representative a w∈Cell a :=
  Ioc_subset_Icc_self (AddCircle.equivIoc (1:ℝ) a w).2

private theorem rep_apply {B : Type*} {a x : ℝ} {F : ℝ→B}
    (agree : F a=F (a+1)) (hx : x∈Cell a) : F (representative a (x:UnitAddCircle))=F x := by
  by_cases eq : x=a
  · subst x
    have left : (a:UnitAddCircle)=((a+1:ℝ):UnitAddCircle) :=
      (AddCircle.coe_add_period (p:=1) a).symm
    rw [left,show representative a ((a+1:ℝ):UnitAddCircle)=a+1 from
      AddCircle.equivIoc_coe_of_mem (by exact ⟨lt_add_of_pos_right a zero_lt_one,le_rfl⟩)]
    exact agree.symm
  · have right : x∈Ioc a (a+1) := ⟨hx.1.lt_of_ne (Ne.symm eq),hx.2⟩
    rw [show representative a (x:UnitAddCircle)=x from AddCircle.equivIoc_coe_of_mem right]

theorem profile_on_cell {a : ℝ} {f : ℝ→ℝ→ℂ} (agree : MatchingSides a f)
    {x y : ℝ} (hx : x∈Cell a) (hy : y∈Cell a) : profile a f (torusClass x y)=f x y := by
  change f (representative a (x:UnitAddCircle)) (representative a (y:UnitAddCircle))=_
  calc
    _ = f x (representative a (y:UnitAddCircle)) :=
      rep_apply (F:=fun u => f u (representative a (y:UnitAddCircle))) (agree.1 _) hx
    _ = f x y := rep_apply (F:=f x) (agree.2 _) hy

theorem profile_continuous {a : ℝ} {f : ℝ→ℝ→ℂ}
    (cf : Continuous f.uncurry) (agree : MatchingSides a f) : Continuous (profile a f) := by
  let _ : CompactSpace (Cell a) := isCompact_iff_compactSpace.mp isCompact_Icc
  let q : Cell a × Cell a → UnitAddTorus (Fin 2) := fun p => torusClass p.1 p.2
  have cq : Continuous q := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_fst)
    · exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_snd)
  have surj : Surjective q := by
    intro w
    refine ⟨(⟨representative a (w 0),rep_mem a (w 0)⟩,
      ⟨representative a (w 1),rep_mem a (w 1)⟩),?_⟩
    funext i
    fin_cases i
    · exact AddCircle.coe_equivIoc
    · exact AddCircle.coe_equivIoc
  have quotient : IsQuotientMap q := IsQuotientMap.of_surjective_continuous surj cq
  apply quotient.continuous_iff.2
  have pPull : profile a f ∘ q = fun p : Cell a × Cell a => f p.1 p.2 := by
    funext p
    exact profile_on_cell agree p.1.2 p.2.2
  rw [pPull]
  exact cf.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

def periodize {a : ℝ} {f : ℝ→ℝ→ℂ} (cf : Continuous f.uncurry) (agree : MatchingSides a f) :
    C(UnitAddTorus (Fin 2),ℂ) := ⟨profile a f,profile_continuous cf agree⟩

theorem periodize_cell_value {a : ℝ} {f : ℝ→ℝ→ℂ}
    (cf : Continuous f.uncurry) (agree : MatchingSides a f) {x y : ℝ}
    (hx : x∈Cell a) (hy : y∈Cell a) : periodize cf agree (torusClass x y)=f x y :=
  profile_on_cell agree hx hy

theorem periodize_norm_le {a M : ℝ} {f : ℝ→ℝ→ℂ} (cf : Continuous f.uncurry)
    (agree : MatchingSides a f) (Mnon : 0≤M) (bound : ∀ x ∈ Cell a, ∀ y ∈ Cell a, ‖f x y‖≤M) :
    ‖periodize cf agree‖≤M := by
  apply (ContinuousMap.norm_le _ Mnon).2
  intro w
  exact bound _ (rep_mem a (w 0)) _ (rep_mem a (w 1))

end
end KiwiLean.R400.FixedSchifferPeriodize
