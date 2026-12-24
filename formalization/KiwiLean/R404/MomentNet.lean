import KiwiLean.R404.CutoffCoarse

/-! # Dyadic thinning with a prescribed order of the sites

Every removed center is close to a preferred surviving center.
Only a bounded number of nearby survivors need to be updated. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

def Spaced (A : Finset Site) (d : ℕ) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → d ≤ latticeDist i j

def Near (A B : Finset Site) (d : ℕ) :=
  A.filter fun i => ∃ j ∈ A \ B, latticeDist i j ≤ 16*d

theorem near_removed {A B : Finset Site} (d : ℕ) {i : Site} (hi : i ∈ A \ B) :
    i ∈ Near A B d := Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hi).1,i,hi,by rw [latticeDist_self];omega⟩

theorem choose_net (rank : Site → ℕ) (d : ℕ) (dp : 1 ≤ d) (A : Finset Site)
    (inj : InjOn rank A) : ∃ B : Finset Site, B ⊆ A ∧ Spaced B (2*d) ∧
      ∀ i ∈ A \ B, ∃ j ∈ B, rank j < rank i ∧ latticeDist i j ≤ 2*d := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    by_cases h : A.Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,Finset.Subset.rfl,by simp [Spaced],by simp⟩
    obtain ⟨x,hx,low⟩ := Finset.exists_min_image A rank h
    let T := A.filter fun i => 2*d ≤ latticeDist i x
    have sub : T ⊆ A := Finset.filter_subset _ _
    have absent : x ∉ T := fun mem => by
      have far := (Finset.mem_filter.mp mem).2
      rw [latticeDist_self] at far
      omega
    obtain ⟨B,bt,sep,close⟩ := ih T ⟨sub,fun rev => absent (rev hx)⟩ (inj.mono sub)
    have far (i) (hi : i ∈ B) : 2*d ≤ latticeDist i x := (Finset.mem_filter.mp (bt hi)).2
    refine ⟨insert x B,Finset.insert_subset_iff.mpr ⟨hx,bt.trans sub⟩,?_,?_⟩
    · intro i hi j hj ne
      rcases Finset.mem_insert.mp hi with rfl|a <;> rcases Finset.mem_insert.mp hj with rfl|b
      · exact (ne rfl).elim
      · rw [latticeDist_comm];exact far _ b
      · exact far _ a
      exact sep _ a _ b ne
    intro i hi
    obtain ⟨ha,no⟩ := Finset.mem_sdiff.mp hi
    rcases le_or_gt (2*d) (latticeDist i x) with big|small
    · obtain ⟨j,hj,c⟩ := close i (Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨ha,big⟩,fun h => no (Finset.mem_insert_of_mem h)⟩)
      exact ⟨j,Finset.mem_insert_of_mem hj,c⟩
    exact ⟨x,Finset.mem_insert_self _ _,lt_of_le_of_ne (low _ ha) (fun eq =>
      no (Finset.mem_insert.mpr (.inl (inj hx ha eq).symm))),small.le⟩

theorem cell_dist {d : ℕ} (dp : 1 ≤ d) {x y : Site} (h : latticeDist x y ≤ 16*d) :
    latticeDist (cell (d-1) x) (cell (d-1) y) ≤ 16 := by
  have axis (a b : ℤ) (le : (a-b).natAbs ≤ 16*d) :
      (a/((↑(d-1:ℕ):ℤ)+1)-b/((↑(d-1:ℕ):ℤ)+1)).natAbs ≤ 16 := by
    have p : 0 < (d:ℤ) := by omega
    rw [show (↑(d-1:ℕ):ℤ)+1 = d by omega]
    have hi := Int.emod_lt_of_pos a p
    have lo := Int.emod_nonneg a p.ne'
    have hi' := Int.emod_lt_of_pos b p
    have lo' := Int.emod_nonneg b p.ne'
    have z := Int.emod_add_mul_ediv a d
    have z' := Int.emod_add_mul_ediv b d
    have aux : -17 < a/(d:ℤ)-b/(d:ℤ) ∧ a/(d:ℤ)-b/(d:ℤ) < 17 := by
      constructor <;> rw [← mul_lt_mul_iff_right₀ p,mul_sub] <;> omega
    omega
  exact max_le (axis y.1 x.1 ((le_max_left ..).trans h))
    (axis y.2 x.2 ((le_max_right ..).trans h))

theorem local_count {A : Finset Site} {d : ℕ} (dp : 1 ≤ d) (sp : Spaced A d) (z : Site) :
    (A.filter fun i => latticeDist i z ≤ 16*d).card ≤ 33^2 := by
  let T := A.filter fun i => latticeDist i z ≤ 16*d
  have inj : InjOn (cell (d-1)) T := by
    intro i hi j hj eq
    by_contra ne
    have low := sp i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne
    have high : latticeDist j i ≤ d-1 := same_cell eq
    rw [latticeDist_comm] at high
    omega
  have sub : (T.image (cell (d-1)) : Set Site) ⊆ boxAround (cell (d-1) z) 16 := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    rw [boxAround,mem_ofPred,latticeDist_comm]
    exact cell_dist dp (Finset.mem_filter.mp hi).2
  have c := Set.ncard_le_ncard sub (finite_boxAround _ _)
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn inj,ncard_boxAround] at c
  exact c

theorem near_count {A : Finset Site} {d : ℕ} (dp : 1 ≤ d) (sp : Spaced A d) (B : Finset Site) :
    (Near A B d).card ≤ 33^2 * (A \ B).card := by
  have sub : Near A B d ⊆ (A \ B).biUnion fun j =>
      A.filter fun i => latticeDist i j ≤ 16*d := by
    intro i hi
    obtain ⟨a,j,hj,le⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨a,le⟩⟩
  apply (Finset.card_le_card sub).trans
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum (s:=A \ B)
    (fun j _ => local_count dp sp j)).trans_eq (by rw [Finset.sum_const,smul_eq_mul,mul_comm]))

#print axioms choose_net
#print axioms near_count
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
