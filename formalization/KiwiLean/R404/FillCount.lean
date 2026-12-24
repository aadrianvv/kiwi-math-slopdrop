import KiwiLean.R404.FillComponents

/-! # Reconstructing the four arms from distinct spanning components -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}
variable {W A B : Finset Site} {R γ : ℝ}
open Fan

theorem spans_arm (wide : r+1 < s) (st : s < t)
    (arms : physicalArms 0 s u) (ok : safe u r s) (hit : spans r t u) :
    physicalArms 0 t u := by
  obtain ⟨col,P,sep⟩ := hit
  obtain ⟨A,loc⟩ := (at_origin ..).mp arms
  obtain ⟨F⟩ := make_fan wide A loc
  have reach (i) : ∃ j, col i = c A j ∧
      Walk (patchSites t u (col i)) (root A j) (P i).tip := by
    obtain ⟨Q,hq⟩ := truncate (P i) wide.le st (fun {_} _ => rfl)
    obtain ⟨j,eq,path⟩ := channels F Q ok
    rw [hq] at path
    refine ⟨j,eq,?_⟩
    have link : Walk (patchSites s u (col i)) (root A j) (F.port j).entry := by
      rw [eq];exact F.rooted j
    exact ((link.trans (path.symm.mono sdiff_subset)).mono
      (patch_mono st.le ..)).trans ((P i).trace.mono sdiff_subset)
  choose σ good route using reach
  let V (i) := {z | Walk (patchSites t u (col i)) (root A (σ i)) z}
  have dis {i j} (ne : i ≠ j) : Disjoint (V i) (V j) := by
    refine disjoint_left.mpr fun z a b => ?_
    have l := (route i).symm.trans a
    have h := (Walk.symm b).trans (route j)
    have eq : col i = col j := l.target_mem.2.2.symm.trans h.1.2.2
    exact sep i j ne (patch_out wide st arms ok (P i).far (P j).far (l.trans (h.mono (by rw [eq]))))
  have inj : Function.Injective σ := by
    intro i j eq
    by_contra ne
    have l : root A (σ i) ∈ V i := Walk.refl (route i).1
    have h : root A (σ j) ∈ V j := Walk.refl (route j).1
    exact disjoint_left.mp (dis ne) l (by rw [eq];exact h)
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj)
  have inv (n) : σ (e.symm n) = n := e.apply_symm_apply n
  apply (at_origin ..).mpr
  refine ⟨⟨A.direction,A.ordered,A.first,fun n => V (e.symm n),
    fun _ _ ne => dis (e.symm.injective.ne ne),?_,?_⟩,fun _ _ h => (Walk.target_mem h).1⟩
  · intro n z hz
    have h := (Walk.target_mem hz).2
    exact ⟨h.1,h.2.trans ((good _).trans (congrArg (c A) (inv n)))⟩
  intro n
  have path := route (e.symm n)
  have l := (path.restrict_of_component (V:=V (e.symm n)) (fun _ hz => hz)).mono inter_subset_right
  rw [inv] at l
  exact ⟨_,(P (e.symm n)).far,l⟩

def crossings (A : Finset Site) (r t : ℕ) :=
  {u : Config | ∀ i ∈ A, spans r t (shiftConfig i u)}

theorem Clean.count (C : Clean A r b s t w) :
    w ∈ hit A t ↔ coat A r w ∈ crossings A r t := by
  apply forall₂_congr
  intro i hi
  let W := A.erase i
  have sub : W ⊆ A := Finset.erase_subset _ _
  have miss : i ∉ W := Finset.notMem_erase _ _
  have eq := C.single hi miss sub
  have ok := safe_congr eq le_rfl (C.valid hi)
  have yes := (physical_congr (eq.mono sdiff_subset)).mp (C.arms i hi)
  have arms := (physical_shift i 0 s (coat W r w)).mp (by simpa only [add_zero] using yes)
  have same : EqOn (shiftConfig i (coat W r w)) (shiftConfig i (coat A r w)) (GPSLocal.band 0 r t) := by
    have e := C.add hi miss sub
    rw [show insert i W = A from Finset.insert_erase hi] at e
    rw [e,solid_shift]
    exact solid_same.mono (sdiff_subset_compl _ _)
  have shift : physicalArms i t (coat W r w) ↔ physicalArms 0 t (shiftConfig i (coat W r w)) := by
    simpa only [add_zero] using physical_shift i 0 t (coat W r w)
  rw [C.other hi miss sub,shift,← spans_congr same]
  have wide := C.rb.trans (Nat.lt_of_succ_lt C.bs)
  exact ⟨arm_spans (wide.trans C.st),spans_arm wide C.st arms ok⟩

#print axioms Clean.count
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
