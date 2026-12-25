import KiwiLean.R404.RingRoughGateScales

/-! A fixed finite list of ordinary two-terminal path tests implements
the gate matrix at every mesh, without comparing sites between meshes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open Nolin Nolin.Gates ArmMenger Fan Fill
open KiwiLean.R404.GPSRoom
open scoped Classical

def rowPoint (l r : ℕ) (j : Fin (8*l)) : Site := rimAt (l*r) ((j.val:ℤ)*r)

theorem row_mem {l r : ℕ} {y : Site} :
    y ∈ row l r ↔ ∃ j : Fin (8*l), rowPoint l r j = y := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩
  rintro ⟨j,rfl⟩
  exact Finset.mem_image.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,rfl⟩

abbrev GateIndex (l : ℕ) := Bool × (Fin (8*l) ⊕ Fin (8*(2*l)) ⊕ (Fin (8*l) × Fin (8*(2*l))))

def gateQuery (l r s t : ℕ) (u : Config) (idx : GateIndex l) : Prop :=
  match idx.2 with
  | .inl i => link s t u idx.1 (gate r (rowPoint l r i)) (rim (s+1))
  | .inr (.inl j) => link s t u idx.1 (gate r (rowPoint (2*l) r j)) (rim t)
  | .inr (.inr (i,j)) =>
    link s t u idx.1 (gate r (rowPoint l r i)) (gate r (rowPoint (2*l) r j))

def gateAnswer (l : ℕ) (bits : GateIndex l → Bool) : Prop :=
  ∃ (col : Fin 4 → Bool) (L : Fin 4 → Fin (8*l)) (R : Fin 4 → Fin (8*(2*l))),
    (∀ i, bits (col i,.inl (L i)) ∧ bits (col i,.inr (.inl (R i)))) ∧
    ∀ i j, col i = col j → (bits (col i,.inr (.inr (L i,R j))) ↔ i = j)

theorem read_matrix (l r s t : ℕ) (u : Config) :
    matrix l r s t u ↔ gateAnswer l (fun i => decide (gateQuery l r s t u i)) := by
  constructor
  · rintro ⟨col,L,R,cells,tests⟩
    choose p hp using fun i => row_mem.mp (cells i).1
    choose q hq using fun i => row_mem.mp (cells i).2.1
    refine ⟨col,p,q,?_,?_⟩
    · intro i
      simpa [gateQuery,hp,hq] using (cells i).2.2
    intro i j eq
    simpa [gateQuery,hp,hq] using tests i j eq
  rintro ⟨col,p,q,cells,tests⟩
  refine ⟨col,fun i => rowPoint l r (p i),fun i => rowPoint (2*l) r (q i),?_,?_⟩
  · intro i
    refine ⟨row_mem.mpr ⟨p i,rfl⟩,row_mem.mpr ⟨q i,rfl⟩,?_⟩
    exact ⟨of_decide_eq_true (cells i).1,of_decide_eq_true (cells i).2⟩
  intro i j eq
  exact decide_eq_true_iff.symm.trans (tests i j eq)

theorem matrix_cauchy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {l : ℕ} {r s t : ℕ → ℕ} {u : ℕ → Ω → Config}
    (good : ∀ i : GateIndex l, eventCauchy μ (fun n => {ω | gateQuery l (r n) (s n) (t n) (u n ω) i})) :
    eventCauchy μ (fun n => {ω | matrix l (r n) (s n) (t n) (u n ω)}) := by
  convert eventCauchy_formula μ _ good (gateAnswer l) using 1
  funext n
  exact Set.ext fun ω => read_matrix ..

#print axioms matrix_cauchy
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
