import KiwiLean.R404.Dec23GPSArmSeparation
import KiwiLean.R404.GateRim

/-! # Alternation at the first contacts with a lattice square

A monochromatic pair of consecutive contacts would allow us to paint
the rim interval joining them without changing any of the four stopped
arms. This would join two opposite rays inside the punctured square.
-/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set Clock
open scoped Classical

private theorem colors_of_neighbors (c : Fin 4 → Bool)
    (ne : ∀ i j : Fin 4, i.val+1 = j.val → c i ≠ c j) :
    ∀ i, c i = parityColor (c 0) i := by
  have a := ne 0 1 rfl
  have b := ne 1 2 rfl
  have d := ne 2 3 rfl
  have flip (x y : Bool) (h : x ≠ y) : y = !x := by cases x <;> cases y <;> simp_all
  have e₁ := flip _ _ a
  have e₂ := flip _ _ b
  have e₃ := flip _ _ d
  intro i
  fin_cases i <;> simp [parityColor,e₃,e₂,e₁]

theorem sorted_alternating {R : ℕ} (rp : 2 ≤ R) {ω : Config}
    (A : Threads ω {z | latticeDist 0 z = R}) (x : Fin 4 → Site)
    (edge : ∀ i, latticeDist 0 (x i) = R)
    (land : ∀ i, Walk (A.region i ∩ insert (x i) (boxAround 0 (R-1)))
      (neighbor (A.direction i)) (x i)) :
    ∃ σ : Equiv.Perm (Fin 4), StrictMono (fun i => rimKey R (x (σ i))) ∧
      ∃ c : Bool, ∀ i, parityColor A.first (σ i) = parityColor c i := by
  let key := fun i => rimKey R (x i)
  have inj : Function.Injective key := by
    intro i j eq
    have same : x i = x j := (rimAt_key (edge i)).symm.trans
      ((congrArg (rimAt (R:ℤ)) eq).trans (rimAt_key (edge j)))
    by_contra ne
    have hi := (land i).target_mem.1
    rw [same] at hi
    exact Set.disjoint_left.mp (A.disjoint ne) hi (land j).target_mem.1
  let σ := Tuple.sort key
  have sorted : StrictMono (fun i => key (σ i)) :=
    (Tuple.monotone_sort key).strictMono_of_injective (inj.comp σ.injective)
  refine ⟨σ,sorted,parityColor A.first (σ 0),colors_of_neighbors
    (fun i => parityColor A.first (σ i)) ?_⟩
  intro i j next same
  have lt : i < j := by omega
  let V := {z | latticeDist 0 z = R ∧ rimKey R z ∈ Icc (key (σ i)) (key (σ j))}
  let U := fun k => A.region k ∩ insert (x k) (boxAround 0 (R-1))
  let ν : Config := fun q => if q ∈ V then parityColor A.first (σ i) else ω q
  have hit {q : Site} {k : Fin 4} (hq : q ∈ U k) (hv : q ∈ V) : q = x k := by
    rcases hq.2 with eq|small
    · exact eq
    have h : latticeDist 0 q ≤ R-1 := small
    have h' := hv.1
    omega
  have preserve (k : Fin 4) (q : Site) (hq : q ∈ U k) : ν q = parityColor A.first k := by
    unfold ν
    split
    · rename_i hv
      have ke : key k ∈ Icc (key (σ i)) (key (σ j)) := by
        have h := hv.2
        rw [hit hq hv] at h
        exact h
      obtain ⟨l,rfl⟩ := σ.surjective k
      have il : i ≤ l := sorted.le_iff_le.mp ke.1
      have lj : l ≤ j := sorted.le_iff_le.mp ke.2
      rcases (show l = i ∨ l = j by omega) with rfl|rfl
      · rfl
      · exact same
    exact (A.colored k q hq.1).2
  let B : Threads ν {z | latticeDist 0 z = R} :=
    { A with
      region := U
      disjoint := fun {_ _} ne => (A.disjoint ne).mono inter_subset_left inter_subset_left
      colored := fun k q hq => ⟨(A.colored k q hq.1).1,preserve k q hq⟩
      reaches := fun k => ⟨x k,edge k,land k⟩ }
  let S := {q | q ∈ boxAround 0 R ∧ q ≠ 0 ∧ ν q = parityColor A.first (σ i)}
  have allowed (k : Fin 4) (eq : parityColor A.first k = parityColor A.first (σ i)) :
      U k ⊆ S := by
    intro q hq
    refine ⟨?_,(A.colored k q hq.1).1,(preserve k q hq).trans eq⟩
    change latticeDist 0 q ≤ R
    rcases hq.2 with e|small
    · exact (e ▸ edge k : latticeDist 0 q = R).le
    exact (show latticeDist 0 q ≤ R-1 from small).trans (Nat.sub_le _ _)
  have bridge : Walk S (x (σ i)) (x (σ j)) := by
    apply (rim_walk rp (edge _) (edge _) (sorted lt).le).mono
    intro q hq
    refine ⟨hq.1.le,?_,ite_eq_left hq⟩
    intro e
    have h := hq.1
    rw [e,latticeDist_self] at h
    omega
  exact GPSLocal.opposite_clusters B (σ.injective.ne lt.ne) same
    ((((land _).mono (allowed _ rfl)).trans bridge).trans ((land _).mono (allowed _ same.symm)).symm)

#print axioms sorted_alternating
end KiwiLean.R404.Triangular.Nolin.Gates
