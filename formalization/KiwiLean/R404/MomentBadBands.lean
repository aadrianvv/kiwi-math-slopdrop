import KiwiLean.R404.MomentUnsafe

/-! # The finite union bound after conditioning all the marked disks -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open KiwiLean.R398 KiwiLean.R398.Arm Real GPSLocal.Splice
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

def bands (r b : ℕ) (A : Finset Site) :=
  ⋃ i ∈ A, shiftConfig i ⁻¹' unsafeBand r b

theorem band_conditional {A : Finset Site} {R : ℝ} (rp : 0 ≤ R) {L : ℕ}
    (size : 2*(R+2) ≤ L) (sep : Spaced A (2*L+1))
    {r b : ℕ} (rb : r ≤ b) (bl : b ≤ L) {δ : ℝ}
    (price : (siteLaw half).real (unsafeBand r b) ≤ δ * Clock.weight (Clock.diskExit R)) :
    (siteLaw half).real (bands r b A ∩ exits R A) ≤
      A.card * δ * (siteLaw half).real (exits R A) := by
  let μ := siteLaw half
  have one (i : Site) (hi : i ∈ A) :
      μ.real ((shiftConfig i ⁻¹' unsafeBand r b) ∩ exits R A) ≤ δ * μ.real (exits R A) := by
    let B := A.erase i
    have sub : B ⊆ A := Finset.erase_subset _ _
    have reads : Pivotal.ReadsSites (boxAround i L) (shiftConfig i ⁻¹' unsafeBand r b) := by
      intro u v eq
      apply unsafe_local rb (shiftConfig i u) (shiftConfig i v)
      intro x hx
      apply eq (i+x)
      rw [boxAround,mem_ofPred,latticeDist,add_sub_cancel_left]
      exact Nat.le_trans (by simpa [boxAround,latticeDist] using hx : siteRadius x ≤ b) bl
    have off : Disjoint (boxAround i L) (disks L B) := by
      apply disjoint_left.mpr
      intro z hz h'
      obtain ⟨j,hj,b⟩ := mem_iUnion₂.mp h'
      have far := sep i hi j (sub hj) (Finset.mem_erase.mp hj).1.symm
      have tri := latticeDist_triangle i z j
      rw [latticeDist_comm z j] at tri
      have l : latticeDist i z ≤ L := hz
      have h : latticeDist j z ≤ L := b
      omega
    have finite : (disks L B).Finite := B.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
    have incl : exits R A ⊆ exits R B := fun _ h _ m => h _ (sub m)
    have identity : μ.real (exits R A) =
        Clock.weight (Clock.diskExit R) * μ.real (exits R B) := by
      have eq : exits R A = exitAt R i ∩ exits R B := by
        ext w
        constructor
        · intro h
          exact ⟨h i hi,incl h⟩
        rintro ⟨x,y⟩ j hj
        by_cases ij : j = i
        · exact ij.symm ▸ x
        exact y j (Finset.mem_erase.mpr ⟨ij,hj⟩)
      unfold μ
      rw [eq,Pivotal.measureReal_inter_of_reads half (finite_boxAround ..) finite off
        (exit_local rp size i) (exits_local rp size B),exit_price rp]
    apply (measureReal_mono (inter_subset_inter Subset.rfl incl)).trans
    rw [identity,← mul_assoc]
    unfold μ
    rw [Pivotal.measureReal_inter_of_reads half (finite_boxAround ..) finite off reads
      (exits_local rp size B),← map_measureReal_apply
      (measurePreserving_shiftConfig half i).measurable (unsafe_meas rb),
      (measurePreserving_shiftConfig half i).map_eq]
    exact mul_le_mul_of_nonneg_right price measureReal_nonneg
  simp only [bands,iUnion_inter]
  exact ((measureReal_biUnion_finset_le ..).trans (Finset.sum_le_sum one)).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc])

def longEvent (r t : ℕ) (A : Finset Site) : Set Config :=
  {w | ∀ i ∈ A, w ∈ frozen i r t}

theorem long_includes (r t : ℕ) (A : Finset Site) :
    hit A t ⊆ longEvent r t A := fun w hw i hi =>
  ⟨w,fun _ _ bad => (bad rfl).elim,hw i hi⟩

theorem long_cut {A : Finset Site} {R : ℝ} {r b s t : ℕ} (rp : 1 ≤ r)
    (rb : r+1 < b) (bs : b+1 < s) (st : s < t) (near : 2*(s:ℝ) < R) (E : Set Config) :
    E ∩ longEvent r t A ∩ exits R A ⊆
      (E ∩ hit A t ∩ exits R A) ∪ ((bands r b A ∩ exits R A) ∪ (bands b s A ∩ exits R A)) := by
  rintro w ⟨⟨yes,long⟩,gate⟩
  apply or_iff_not_imp_right.mpr
  intro off
  refine ⟨⟨yes,fun i hi => ?_⟩,gate⟩
  exact (root_extension rp rb bs st near i w (gate i hi)
    (fun h => off (.inl ⟨mem_iUnion₂.mpr ⟨i,hi,h⟩,gate⟩))
    (fun h => off (.inr ⟨mem_iUnion₂.mpr ⟨i,hi,h⟩,gate⟩))).mpr (long i hi)

#print axioms band_conditional
#print axioms long_cut
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
