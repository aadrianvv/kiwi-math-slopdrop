import KiwiLean.S0047.FiniteSixClassifier

/-! A cover consists of signed packet inequalities and a residual
list of explicit signed paths. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape

structure SixCone where
  gaps : SixLabel
  first : ℕ
  second : ℕ
  third : ℕ
  fourth : ℕ
  fifth : ℕ

def SixCone.fits (P : SixCone) (x : SixLabel) : Prop :=
  x.b+P.gaps.a ≤ x.a ∧ x.c+P.gaps.b ≤ x.b ∧ x.d+P.gaps.c ≤ x.c ∧
  x.e+P.gaps.d ≤ x.d ∧ x.f+P.gaps.e ≤ x.e ∧ P.gaps.f ≤ x.f ∧
  P.first ≤ x.a ∧ P.second ≤ x.a+x.b ∧ P.third ≤ x.a+x.b+x.c ∧
  P.fourth ≤ x.a+x.b+x.c+x.d ∧ P.fifth ≤ x.a+x.b+x.c+x.d+x.e

instance (P : SixCone) (x : SixLabel) : Decidable (P.fits x) := by
  unfold SixCone.fits
  infer_instance

def SixCone.valid (i : Fin 55) (P : SixCone) : Prop :=
  ∀ {μ : YoungDiagram}, Tableau (i.val+10) μ → μ.colLen 0 = 6 →
    P.fits (sixLabel μ) → Both (finiteSource i) μ

def SixLabel.valid (i : Fin 55) (x : SixLabel) : Prop :=
  Both (rowsShape (finiteSourceRows i)) (six x.a x.b x.c x.d x.e x.f)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem six_cone {i : Fin 55} {s w : List ℕ} {a b c d e f j k l m n p q r u v : ℕ}
    (seed : Both (rowsShape s) (six a b c d e f))
    (ord : b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e)
    (data : SixData i s w j k l m n p q r u v) :
    SixCone.valid i ⟨⟨a-b,b-c,c-d,d-e,e-f,f⟩,p+a,q+a+b,r+a+b+c,u+a+b+c+d,v+a+b+c+d+e⟩ := by
  intro μ t h H
  simp only [SixCone.fits,sixLabel] at H
  exact six_transfer seed ord data t h (by omega) (by omega)

def sixCovered (P : List SixCone) (E : List SixLabel) (x : SixLabel) :=
  P.any (fun p => decide (p.fits x)) || decide (x ∈ E)

attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem six_row_coverage {i : Fin 55} {g : ℕ} (P : List SixCone) (E : List SixLabel)
    (all : sixAll (i.val+10) g (sixCovered P E) = true)
    (good : ∀ p ∈ P, SixCone.valid i p) (paths : ∀ x ∈ E, SixLabel.valid i x)
    {μ : YoungDiagram} (t : Tableau (i.val+10) μ) (height : μ.colLen 0 = 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+g) : Both (finiteSource i) μ := by
  have size : μ.card = i.val+10 := by simpa using (Fintype.card_congr t).symm
  have H := six_all_at all size height thin
  simp only [sixCovered,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at H
  rcases H with ⟨p,hp,hit⟩|ex
  · exact good p hp t height hit
  exact six_from_rows (paths _ ex) height ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms six_cone
#print axioms six_row_coverage
end
end KiwiLean.S0047.FiniteCore
