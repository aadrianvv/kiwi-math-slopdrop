import KiwiLean.R404.CorridorJoin

/-! # The matrix of monochromatic gate connections

Four spanning components are detected by four positive rim-to-gate
tests at each rim, four positive gate-to-gate tests and the negative
off-diagonal tests for each color. The number of available gates is
independent of the lattice mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open scoped Classical Topology
open ArmMenger Fan Fill

variable {n r s t h : ℕ} {u : Config} {i j : Site} {d : Bool}

def matrix (n r s t : ℕ) (u : Config) :=
  ∃ (col : Fin 4 → Bool) (L R : Fin 4 → Site),
    (∀ i, L i ∈ row n r ∧ R i ∈ row (2*n) r ∧
      link s t u (col i) (gate r (L i)) (rim (s+1)) ∧ link s t u (col i) (gate r (R i)) (rim t)) ∧
    ∀ i j, col i = col j → (link s t u (col i) (gate r (L i)) (gate r (R j)) ↔ i = j)

theorem read (scale : Scales n r h s t) (clear : good n r h u) :
    spans s t u ↔ matrix n r s t u := by
  constructor
  · rintro ⟨col,P,distinct⟩
    choose L hl x hx wx using fun i => middle scale (P i) (Or.inl rfl)
    choose R hr y hy wy using fun i => middle scale (P i) (Or.inr rfl)
    have endp i := (wy i).symm.trans (P i).trace
    refine ⟨col,L,R,fun i => ⟨hl i,hr i,⟨_,hx i,_,(P i).near,(wx i).symm⟩,
      ⟨_,hy i,_,(P i).far,endp i⟩⟩,?_⟩
    intro i j eq
    rw [transfer scale clear (hl i) (hr j) (hx i) (hy j) (P i).near (P j).far (wx i).symm
      (show Walk (shellSites s t u (col i)) (y j) (P j).tip by rw [eq];exact endp j)]
    constructor
    · intro w
      exact by_contra fun ne => distinct _ _ ne ((P i).trace.symm.trans w)
    rintro rfl
    exact (P i).trace
  rintro ⟨col,L,R,cells,tests⟩
  choose x hx a ha p using fun i => (cells i).2.2.1
  choose y hy b hb q using fun i => (cells i).2.2.2
  have walks (i j) (eq : col i = col j) :
      Walk (shellSites s t u (col i)) (a i) (b j) ↔ i = j :=
    (transfer scale clear (cells i).1 (cells j).2.1 (hx i) (hy j) (ha i) (hb j) (p i)
      (show Walk (shellSites s t u (col i)) (y j) (b j) by rw [eq];exact q j)).symm.trans
      (tests _ _ eq)
  have path i := (walks i i rfl).mpr rfl
  refine ⟨col,fun i => ⟨a i,b i,ha i,hb i,path i⟩,?_⟩
  intro i j ne conn
  have w := (path i).trans conn
  have eq : col i = col j := w.target_mem.1.2.2.symm.trans (path j).target_mem.1.2.2
  exact ne ((walks _ _ eq).mp w)

#print axioms read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
