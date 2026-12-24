import KiwiLean.R404.CorridorCut
import KiwiLean.R404.Dec23TwoSignSixWindow

/-! # Two close visits by distinct spanning components force six arms

Take the two simple passages through a box. The two sides of each
visit provide four open arms. Their lack of a local connection
supplies a closed separator with two further arms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open scoped Classical Topology
open ArmMenger

variable {U V : Set Site} {x y a b z u c : Site} {r t : ℕ} {w : Config}

private def Branch.weaken (P : Branch U c r t) (h : U ⊆ V) : Branch V c r t :=
  ⟨_,_,_,P.sub.trans (inter_subset_inter h Subset.rfl),P.start,P.stop,P.path⟩

private theorem combine (P : Fin 2 → Branch U c r t) (Q : Fin 2 → Branch V c r t)
    (dp : Disjoint (P 0).region (P 1).region) (dq : Disjoint (Q 0).region (Q 1).region)
    (dis : Disjoint U V) (left : U ⊆ openSites w) (right : V ⊆ openSites w)
    (extra : TwoClosedArms w c r t) : HasShortcutSixArms w c r t := by
  obtain ⟨D,E,i,j,k,l,de,sd,se,hi,hj,hk,hl,di,ej⟩ := extra
  let L : Fin 4 → Branch (openSites w) c r t :=
    ![(P 0).weaken left,(P 1).weaken left,(Q 0).weaken right,(Q 1).weaken right]
  let R : Fin 2 → Branch {z | w z = false} c r t :=
    ![⟨D,i,k,sd,hi,hk,di⟩,⟨E,j,l,se,hj,hl,ej⟩]
  have clear (a b) : Disjoint (P a).region (Q b).region :=
    dis.mono ((P a).sub.trans inter_subset_left) ((Q b).sub.trans inter_subset_left)
  have white : Pairwise fun i j => Disjoint (L i).region (L j).region := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact dp | exact dp.symm | exact dq | exact dq.symm | exact clear _ _ | exact (clear _ _).symm
  have black : Pairwise fun i j => Disjoint (R i).region (R j).region := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact de | exact de.symm
  have both i j : Disjoint (L i).region (R j).region :=
    Set.disjoint_left.mpr fun _ l r => Bool.false_ne_true
      (((R j).sub r).1.symm.trans ((L i).sub l).1)
  let F : ∀ i, Branch (SixArmColors w i) c r t := fun i =>
    match i with
    | .inl a => L a
    | .inr b => R b
  refine ⟨⟨fun i => (F i).region,fun i => (F i).source,fun i => (F i).target,?_,
    fun i => (F i).sub,fun i => (F i).start,fun i => (F i).stop,fun i => (F i).path⟩⟩
  rintro (i|i) (j|j) ne
  · exact white (fun e => ne (congrArg Sum.inl e))
  · exact both _ _
  · exact (both _ _).symm
  exact black (fun e => ne (congrArg Sum.inr e))

private theorem leaves (step : r+1 < t) (p : Simple U x y) (left : U ⊆ openSites w)
    (hx : x ∉ boxAround c t) (hz : z ∈ U) (near : z ∈ boxAround c r) :
    ∃ a ∉ boxAround c t, Walk (openSites w ∩ boxAround c (t+1)) z a := by
  have start : z ∈ boxAround c t := (show latticeDist c z ≤ r from near).trans (by omega)
  rcases ((p.go hz).symm.mono left).stay_or_first_exit start with full|⟨a,b,path,e,h,out⟩
  · exact (hx full.target_mem.2).elim
  have next := (latticeDist_triangle c a b).trans (Nat.add_le_add
    (show latticeDist c a ≤ t from path.target_mem.2) (adjacent_latticeDist_le_one e))
  exact ⟨b,out,(path.mono (inter_subset_inter Subset.rfl
    (fun _ q => Nat.le_succ_of_le q))).tail e ⟨h,next⟩⟩

theorem six (step : r+1 < t) (p : Simple U x y) (q : Simple V a b)
    (dis : Disjoint U V) (left : U ⊆ openSites w) (right : V ⊆ openSites w)
    (hx : x ∉ boxAround c t) (hy : y ∉ boxAround c t)
    (ha : a ∉ boxAround c t) (hb : b ∉ boxAround c t)
    (hz : z ∈ U) (hu : u ∈ V) (nz : z ∈ boxAround c r) (nu : u ∈ boxAround c r)
    (split : ¬Walk (openSites w ∩ boxAround c (t+1)) z u) :
    shellArms 4 w c (r+1) t := by
  obtain ⟨P,dp⟩ := p.pair step.le hx hy hz nz
  obtain ⟨Q,dq⟩ := q.pair step.le ha hb hu nu
  obtain ⟨i,out,wz⟩ := leaves step p left hx hz nz
  obtain ⟨j,away,wu⟩ := leaves step q right ha hu nu
  have extra := twoClosedArms_of_no_shortcut step.le (Nat.le_succ _) nz nu wz wu out away split
  exact (physical_six_is_shell (by omega)).mp
    (annularShortcutSixArms_of_sixArms step (combine P Q dp dq dis left right extra))

#print axioms six
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
