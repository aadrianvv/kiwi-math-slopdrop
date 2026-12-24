import KiwiLean.R404.MomentWindow
import KiwiLean.R404.TriangularSpatialRounding

/-! # Ordered separated tuples in a finite frame -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

def valid {k : ℕ} (r : ℕ) (A : Finset Site) (x : Fin k → Site) : Prop :=
  (∀ a, ¬ close A r (x a)) ∧ Pairwise fun i j => r < latticeDist (x i) (x j)

def terms {k : ℕ} (r : ℕ) (p : Finset Site → ℝ) (A : Finset Site) (x : Fin k → Site) :=
  if valid r A x then p (A ∪ Finset.univ.image x) else 0

theorem valid_cons {k : ℕ} (r : ℕ) (A : Finset Site) (z : Site) (x : Fin k → Site) :
    valid r A (Fin.cons z x) ↔ ¬ close A r z ∧ valid r (insert z A) x := by
  constructor
  · rintro ⟨avoid,sep⟩
    refine ⟨by simpa using avoid 0,?_,?_⟩
    · rintro a ⟨i,hi,le⟩
      rcases Finset.mem_insert.mp hi with rfl|old
      · have d := sep (show (0:Fin (k+1)) ≠ a.succ from (Fin.succ_ne_zero _).symm)
        simp only [Fin.cons_zero,Fin.cons_succ] at d
        exact d.not_ge le
      exact avoid a.succ ⟨i,old,by simpa using le⟩
    intro i j ne
    simpa using sep (show i.succ ≠ j.succ from fun eq => ne (Fin.succ_injective _ eq))
  rintro ⟨free,avoid,sep⟩
  have far (a : Fin k) : r < latticeDist z (x a) :=
    lt_of_not_ge fun h => avoid a ⟨z,Finset.mem_insert_self _ _,h⟩
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using free
    | succ i =>
      rintro ⟨j,hj,h⟩
      exact avoid i ⟨j,Finset.mem_insert_of_mem hj,by simpa using h⟩
  intro i j ne
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · simpa using far _
  · rw [latticeDist_comm]
    simpa using far _
  · exact sep (fun eq => ne (congrArg Fin.succ eq))

theorem terms_cons {k : ℕ} (r : ℕ) (p : Finset Site → ℝ) (A : Finset Site)
    (z : Site) (x : Fin k → Site) :
    terms r p A (Fin.cons z x) =
      if ¬ close A r z then terms r p (insert z A) x else 0 := by
  have eq : A ∪ Finset.univ.image (Fin.cons z x) = insert z A ∪ Finset.univ.image x := by
    ext j
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,
      Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,Finset.mem_insert]
    aesop
  rw [terms,valid_cons,eq,terms]
  split_ifs <;> tauto

theorem thin_sum (r : ℕ) (W : Finset Site) (p : Finset Site → ℝ) (k : ℕ) (A : Finset Site) :
    thin r W p k A = ∑ x : Fin k → W, terms r p A (fun i => (x i).val) := by
  induction k generalizing A with
  | zero => simp [thin,terms,valid,Pairwise]
  | succ k ih =>
    let f := Fin.consEquiv (fun _ : Fin (k+1) => ↥W)
    rw [thin,Finset.sum_filter,← Finset.sum_attach,← Equiv.sum_comp f,Fintype.sum_prod_type]
    apply Finset.sum_congr (show W.attach = Finset.univ by simp)
    intro z _
    rw [ih]
    have eq (x : Fin k → W) :
        (fun i => (f (z,x) i).val) = Fin.cons z.val (fun i => (x i).val) := by
      funext i
      cases i using Fin.cases <;> simp [f]
    simp_rw [eq,terms_cons]
    split <;> simp_all only [Finset.sum_const_zero]

#print axioms thin_sum
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
