import KiwiLean.R404.Dec23GPSMultiSwitch
import KiwiLean.R404.CutoffNeutral

/-! # The obstruction to replacing one deleted pivotal by a closed disk

Only an extra open annular passage matters for this direction.
Together with the four alternating sectors it gives three open
and two closed arms, the precise five-arm event with an area bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal.Fan
open Set Function ArmMenger Pivotal

variable {u : Config} {r t : ℕ} {A : Clock.Threads u {z | latticeDist 0 z = t}}

private def slot (b : Bool) : Fin 3 ⊕ Fin 2 → Option (Fin 4) :=
  if b then Sum.elim ![none,some 0,some 2] ![some 1,some 3]
  else Sum.elim ![none,some 1,some 3] ![some 0,some 2]

theorem open_port (F : Fan r t A) (P : Passage u r t true)
    (safe : u ∉ phaseEvent 3 0 (r+1) t) :
    ∃ n : Fin 4, true = c A n ∧ Walk (shellSites r t u true) P.entry (F.port n).entry := by
  by_contra absent
  let col := fun i : Option (Fin 4) => i.elim true (c A)
  let en := fun i : Option (Fin 4) => i.elim P.entry (fun n => (F.port n).entry)
  let goal := fun i : Option (Fin 4) => i.elim P.tip (fun n => (F.port n).tip)
  let V := fun i => {z | Walk (shellSites r t u (col i)) (en i) z}
  have another (n : Fin 4) : Disjoint (V none) (V (some n)) := by
    refine disjoint_left.mpr fun z h k => ?_
    have X : Walk (shellSites r t u true) P.entry z := h
    have Y : Walk (shellSites r t u (c A n)) (F.port n).entry z := k
    have same : true = c A n := X.target_mem.1.2.2.symm.trans Y.target_mem.1.2.2
    exact absent ⟨n,same,X.trans (same ▸ Y.symm)⟩
  have dis : Pairwise (Disjoint on V) := by
    rintro (a|a) (b|b) ne
    · exact (ne rfl).elim
    · exact another b
    · exact (another a).symm
    exact F.disjoint_clusters (fun h => ne (congrArg some h))
  have paths (n) : Walk (shellSites r t u (col n)) (en n) (goal n) := by
    cases n with
    | none => exact P.trace
    | some j => exact (F.port j).trace
  have inj : Injective (slot A.first) := by
    have f (b : Bool) : ∀ i j, slot b i = slot b j → i = j := by cases b <;> decide
    exact fun _ _ => f _ _ _
  have color (j) : col (slot A.first j) = Sum.elim (fun _ => true) (fun _ => false) j := by
    have h (b : Bool) : ∀ j, (slot b j).elim true (Clock.parityColor b) =
        Sum.elim (fun _ => true) (fun _ => false) j := by cases b <;> decide
    exact h _ _
  apply safe
  refine ⟨⟨V ∘ slot A.first,en ∘ slot A.first,goal ∘ slot A.first,
    fun _ _ ne => dis (inj.ne ne),?_,?_,?_,?_⟩⟩
  · intro j z h
    have W : Walk (shellSites r t u (col (slot A.first j))) (en (slot A.first j)) z := h
    obtain ⟨⟨loc,_,eq⟩,far⟩ := W.target_mem
    refine ⟨⟨?_,far⟩,loc⟩
    rw [color] at eq
    cases j <;> exact eq
  · intro j
    simp only [comp_apply]
    cases slot A.first j with
    | none => exact P.near.le
    | some n => exact (F.port n).near.le
  · intro j
    simp only [comp_apply]
    cases slot A.first j with
    | none => exact P.far
    | some n => exact (F.port n).far
  intro j
  exact ((paths _).restrict_of_component (V:=V (slot A.first j)) (fun _ h => h)).mono
    inter_subset_right

theorem bypass (F : Fan r t A) (P Q : Passage u r t true)
    (safe : u ∉ phaseEvent 3 0 (r+1) t)
    (join : Walk (patchSites t u true) P.tip Q.tip) :
    Walk (shellSites r t u true) P.tip Q.tip := by
  obtain ⟨n,cn,N⟩ := F.open_port P safe
  obtain ⟨m,cm,M⟩ := F.open_port Q safe
  have route (R : Passage u r t true) (k : Fin 4) (eq : true = c A k)
      (W : Walk (shellSites r t u true) R.entry (F.port k).entry) :
      Walk (patchSites t u true) (Clock.neighbor (A.direction k)) R.tip :=
    (show Walk (patchSites t u true) _ _ by rw [eq]; exact F.rooted k).trans
      ((W.symm.trans R.trace).mono sdiff_subset)
  have id : n = m := by
    by_contra ne
    have joined := (route P n cn N).trans (join.trans (route Q m cm M).symm)
    exact opposite_clusters A ne (cn.symm.trans cm) (by
      change Walk (patchSites t u (c A n)) _ _
      rw [← cn]
      exact joined)
  subst m
  exact P.trace.symm.trans (N.trans (M.symm.trans Q.trace))

#print axioms bypass
end KiwiLean.R404.Triangular.GPSLocal.Fan
