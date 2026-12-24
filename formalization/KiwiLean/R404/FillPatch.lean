import KiwiLean.R404.FillGuard

/-! # Restoring one of the marked disks -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}
variable {W A B : Finset Site} {R γ : ℝ}

def exposed (W : Finset Site) (r : ℕ) :=
  {z : Site | ∀ i ∈ W, z = i ∨ r < latticeDist i z}

def patch (i : Site) (r : ℕ) (u w : Config) : Config :=
  fun z => if z ∈ boxAround i r then w z else u z

structure Clean (A : Finset Site) (r b s t : ℕ) (w : Config) : Prop where
  rb : r+1 < b
  bs : b+1 < s
  st : s < t
  apart : Spaced A (2*s+2)
  gap : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → latticeDist i j + s < t ∨ t+s < latticeDist i j
  arms : ∀ i ∈ A, physicalArms i s w
  low : ∀ i ∈ A, safe (shiftConfig i w) r b
  high : ∀ i ∈ A, safe (shiftConfig i w) b s

theorem clean_of_good (rp : 1 ≤ r) (rb : r+1 < b) (bs : b+1 < s) (st : s < t)
    (near : 2*(s:ℝ) < R) (apart : Spaced A (2*s+2))
    (gap : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → latticeDist i j + s < t ∨ t+s < latticeDist i j)
    (h : w ∈ exits R A) (first : w ∉ bands r b A) (last : w ∉ bands b s A) :
    Clean A r b s t w := by
  have arm (i) (hi : i∈A) : physicalArms 0 s (shiftConfig i w) :=
    disk_root (by omega) near (h i hi)
  refine ⟨rb,bs,st,apart,gap,?_,?_,?_⟩
  · intro i hi
    simpa only [add_zero] using (physical_shift i 0 s w).mpr (arm i hi)
  · exact fun i hi => unsafe_safe (physical_mono rp (by omega) (arm i hi))
      fun e => first (mem_iUnion₂.mpr ⟨i,hi,e⟩)
  · exact fun i hi => unsafe_safe (physical_mono (by omega) (by omega) (arm i hi))
      fun e => last (mem_iUnion₂.mpr ⟨i,hi,e⟩)

theorem safe_congr (eq : EqOn u v (boxAround i s)) (bs : b ≤ s)
    (ok : safe (shiftConfig i u) r b) : safe (shiftConfig i v) r b := by
  have same : EqOn (shiftConfig i u) (shiftConfig i v) (GPSLocal.band 0 r b) := by
    intro z hz
    exact eq (x:=i+z) ((origin_dist_moved i z).trans_le (Nat.le_trans hz.1 bs))
  have no : shiftConfig i u ∉ failure r b := fun h => h.elim ok.1 ok.2
  have off : shiftConfig i v ∉ failure r b := fun h => no ((failure_reads r b same).mpr h)
  exact ⟨fun h => off (.inl h),fun h => off (.inr h)⟩

theorem Clean.step (C : Clean A r b s t w) (hi : i ∈ W) (sub : W ⊆ A)
    (eq : EqOn u w (exposed W r)) (yes : u ∈ hit A t) :
    let v := patch i r u w
    Change i r s u v ∧ EqOn v w (exposed (W.erase i) r) ∧ v ∈ hit A t := by
  let v := patch i r u w
  have rb := C.rb
  have bs := C.bs
  have st := C.st
  have ia := sub hi
  have others (z : Site) (hz : z ∈ boxAround i s) (j) (hj : j ∈ W) (ij : i ≠ j) :
      r < latticeDist j z := by
    have d := C.apart i ia j (sub hj) ij
    have e := latticeDist_triangle i z j
    rw [latticeDist_comm z j] at e
    have a : latticeDist i z ≤ s := hz
    omega
  have mid : u i = w i := by
    apply eq
    intro j hj
    exact or_iff_not_imp_left.mpr (others i (by simp [boxAround,latticeDist_self]) j hj)
  have out : EqOn u v (boxAround i r)ᶜ := by
    intro z hz
    simp [v,patch,show z∉boxAround i r from hz]
  have restored : EqOn v w (exposed (W.erase i) r) := by
    intro z hz
    by_cases close : z ∈ boxAround i r
    · simp [v,patch,close]
    rw [← out close]
    apply eq
    intro j hj
    by_cases same : j = i
    · subst j;exact Or.inr (Nat.lt_of_not_ge close)
    exact hz j (Finset.mem_erase.mpr ⟨same,hj⟩)
  have local_eq : EqOn w v (boxAround i s) := by
    intro z hz
    exact (restored (x:=z) (fun j hj => by
      obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
      exact Or.inr (others _ hz j hj ne.symm))).symm
  have low := safe_congr local_eq (by omega : b ≤ s) (C.low i ia)
  have high := safe_congr local_eq le_rfl (C.high i ia)
  have clear : safe (shiftConfig i v) r s := by
    exact ⟨fun ⟨A⟩ => low.1 ⟨ArmMenger.clip_outer_bundle A rb.le (by omega)⟩,
      fun ⟨A⟩ => low.2 ⟨ArmMenger.clip_outer_bundle A rb.le (by omega)⟩⟩
  have same : EqOn (shiftConfig i u) (shiftConfig i v) (boxAround 0 r)ᶜ := by
    intro z hz
    exact out (x:=i+z) (show ¬latticeDist i (i+z) ≤ r by rw [origin_dist_moved];exact hz)
  have free : safe (shiftConfig i u) r s := by
    have no : shiftConfig i v ∉ failure r s := fun h => h.elim clear.1 clear.2
    have off : shiftConfig i u ∉ failure r s :=
      fun h => no ((failure_reads r s (same.mono (sdiff_subset_compl _ _))).mp h)
    exact ⟨fun h => off (.inl h),fun h => off (.inr h)⟩
  have right := (physical_congr (local_eq.mono sdiff_subset)).mp (C.arms i ia)
  have hub : u i = v i := mid.trans (local_eq (by simp [boxAround,latticeDist_self]))
  have ch : Change i r s u v := ⟨by omega,out,hub,
    physical_mono (by omega) st.le (yes i ia),right,free,clear⟩
  refine ⟨ch,restored,?_⟩
  intro j hj
  by_cases sameSite : i = j
  · subst j
    have inner := (physical_shift i 0 s v).mp (by simpa only [add_zero] using right)
    have outer := (physical_shift i 0 t u).mp (by simpa only [add_zero] using yes i ia)
    have full := extend_arms rb bs st same.symm low high inner outer
    simpa only [add_zero] using (physical_shift i 0 t v).mpr full
  have far := C.apart i ia j hj sameSite
  exact ch.other (by omega) (C.gap i ia j hj sameSite) (yes j hj)

#print axioms Clean.step
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
