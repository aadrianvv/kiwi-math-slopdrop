import KiwiLean.R398.KSHexBoundaryParity

/-! # The two halves at an actual marked midpoint have different arc labels
On a closed proper arc, use an angular chart cut at a point strictly
outside the arc. Two tails from the same boundary endpoint into the same
open arc would have an intermediate common angle, contradicting the
single shared endpoint of their two physical lattice half-edges. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Topology Classical
noncomputable section

def outsideArcCut (z : Triple) (i : Fin 4) : ℝ :=
  arcHi z i + (2*π-(arcHi z i-arcLo z i))/2

theorem recut_range {z : Triple} (w : SC.Wide z) {i : Fin 4} {t : ℝ}
    (ht : t∈Icc (arcLo z i) (arcHi z i)) : t-outsideArcCut z i+2*π ∈ Ioo 0 (2*π) := by
  have bd := (arc_bounds w i).2.2.2
  unfold outsideArcCut
  exact ⟨by linarith only [ht.1,bd],by linarith only [ht.2,bd]⟩

theorem recut_read {V : Set Site} (D : Pointed V) (z : Triple) (i : Fin 4) (t : ℝ) :
    (D.repoint (outsideArcCut z i)).edge (t-outsideArcCut z i+2*π)=D.edge t := by
  rw [(D.repoint _).edge_periodic,D.repoint_edge]
  congr 1
  ring

theorem recut_angle {V : Set Site} (D : Pointed V) {z : Triple} (w : SC.Wide z)
    {i : Fin 4} {t : ℝ} (ht : t∈Icc (arcLo z i) (arcHi z i)) :
    (D.repoint (outsideArcCut z i)).offset (D.edge t)=t-outsideArcCut z i+2*π := by
  rw [← recut_read D z i t]
  exact (D.repoint _).offset_edge ⟨(recut_range w ht).1,(recut_range w ht).2.le⟩

theorem recut_cont {V : Set Site} (D : Pointed V) {z : Triple} (w : SC.Wide z) (i : Fin 4) :
    ContinuousOn (D.repoint (outsideArcCut z i)).offset (arcImage D z i) := by
  apply (D.repoint (outsideArcCut z i)).offset_cont
  · rintro _ ⟨t,_,rfl⟩
    exact D.edge_mem t
  · rintro ⟨t,ht,eq⟩
    have rr := recut_range w ht
    rw [← recut_read D z i t] at eq
    exact (SC.dir_ne rr.1 (by linarith only [rr.2]))
      (by
        have h := congrArg (D.repoint (outsideArcCut z i)).relative eq
        rwa [(D.repoint _).relative_edge,(D.repoint _).relative_edge] at h)

private theorem common_strict_level {f g : ℝ → ℝ} {a b : ℝ} (ab : a<b)
    (fc : ContinuousOn f (Icc a b)) (gc : ContinuousOn g (Icc a b))
    (endSame : f b=g b)
    (sameSide : (f b<f a ∧ f b<g a) ∨ (f a<f b ∧ g a<f b)) :
    ∃ s ∈ Ioo a b, ∃ t ∈ Ioo a b, f s=g t := by
  have level : ∃ v, v∈Ioo (min (f a) (f b)) (max (f a) (f b)) ∧
      v∈Ioo (min (g a) (g b)) (max (g a) (g b)) := by
    rcases sameSide with ⟨p,q⟩|⟨p,q⟩
    · let v := (f b+min (f a) (g a))/2
      have hh := lt_min p q
      refine ⟨v,?_,?_⟩
      · rw [min_eq_right p.le,max_eq_left p.le]
        exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith [min_le_left (f a) (g a)]⟩
      · rw [← endSame,min_eq_right q.le,max_eq_left q.le]
        exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith [min_le_right (f a) (g a)]⟩
    · let v := (f b+max (f a) (g a))/2
      have hh := max_lt p q
      refine ⟨v,?_,?_⟩
      · rw [min_eq_left p.le,max_eq_right p.le]
        exact ⟨by dsimp [v]; linarith [le_max_left (f a) (g a)],by dsimp [v]; linarith⟩
      · rw [← endSame,min_eq_left q.le,max_eq_right q.le]
        exact ⟨by dsimp [v]; linarith [le_max_right (f a) (g a)],by dsimp [v]; linarith⟩
  obtain ⟨v,hf,hg⟩ := level
  rw [← uIcc_of_le ab.le] at fc gc
  obtain ⟨s,hs,se⟩ := intermediate_value_uIcc fc (show v∈uIcc (f a) (f b) from ⟨hf.1.le,hf.2.le⟩)
  obtain ⟨t,ht,te⟩ := intermediate_value_uIcc gc (show v∈uIcc (g a) (g b) from ⟨hg.1.le,hg.2.le⟩)
  rw [uIcc_of_le ab.le] at hs ht
  have inner (r : ℝ) (hr : r∈Icc a b) (k : ℝ → ℝ)
      (ve : k r=v) (hv : v∈Ioo (min (k a) (k b)) (max (k a) (k b))) : r∈Ioo a b := by
    constructor
    · refine lt_of_le_of_ne hr.1 ?_
      intro eq
      rw [eq,ve] at hv
      rcases le_total v (k b) with h|h
      · exact (lt_irrefl _) ((min_eq_left h) ▸ hv.1)
      · exact (lt_irrefl _) ((max_eq_left h) ▸ hv.2)
    · refine lt_of_le_of_ne hr.2 ?_
      intro eq
      rw [← eq,ve] at hv
      rcases le_total v (k a) with h|h
      · exact (lt_irrefl _) ((min_eq_right h) ▸ hv.1)
      · exact (lt_irrefl _) ((max_eq_right h) ▸ hv.2)
  exact ⟨s,inner s hs f se hf,t,inner t ht g te hg,se.trans te.symm⟩

namespace MarkedBoundary

variable {V : Set Site} [Finite V] {D : Pointed V} {z : Triple} (M : MarkedBoundary D z)
    (w : SC.Wide z)

include M

theorem half_sample_angle {e : Edge V} (he : exposedMid V e.val.1) :
    ∃ t ∈ Ioo (arcLo z (rawTag D z e)) (arcHi z (rawTag D z e)), D.edge t=halfPoint e (1/2) := by
  have side := halfPoint_frontier he (by norm_num : (1/2:ℝ)∈Icc 0 1)
  have no (i : Fin 3) : D.offset (halfPoint e (1/2))≠z i := by
    intro h
    have eq := D.edge_offset side
    rw [h] at eq
    fin_cases i
    · exact M.half_unmarked_inner e (by norm_num) 1 eq.symm
    · exact M.half_unmarked_inner e (by norm_num) 2 eq.symm
    · exact M.half_unmarked_inner e (by norm_num) 3 eq.symm
  have b : D.offset (halfPoint e (1/2))∈Ioo 0 (2*π) :=
    ⟨D.offset_pos _,D.offset_lt side (M.half_unmarked_inner e (by norm_num) 0)⟩
  exact ⟨_,arcSlot_mem b no,D.edge_offset side⟩

include w

theorem halfTagsJump_actual : M.HalfTagsJump := by
  intro j eq
  let hm := exposed_active (M.exposed j)
  let e : Edge V := half hm false
  let f : Edge V := half hm true
  let i := rawTag D z e
  have eh : exposedMid V e.val.1 := M.exposed j
  have fh : exposedMid V f.val.1 := M.exposed j
  have tagEq : rawTag D z f=i := eq.symm
  have ep : MapsTo (halfPoint e) (Icc 0 1) (arcImage D z i) := M.half_in_arc eh
  have fp : MapsTo (halfPoint f) (Icc 0 1) (arcImage D z i) := by
    rw [← tagEq]
    exact M.half_in_arc fh
  have shared : halfPoint e 1=halfPoint f 1 := by simp only [halfPoint,step_one]; rfl
  have atMark : halfPoint e 1=D.edge (markAngle z j) := by
    rw [halfPoint,step_one,actual_right]
    exact M.read j
  have cp₀ := ep (show (1:ℝ)∈Icc 0 1 by norm_num)
  obtain ⟨p,hp,pEq⟩ := cp₀
  obtain ⟨s,hs,sEq⟩ := M.half_sample_angle eh
  obtain ⟨t,ht,tEq⟩ := M.half_sample_angle fh
  rw [tagEq] at ht
  have bnd := arc_bounds w i
  have pEdge : D.edge p=D.edge (markAngle z j) := pEq.trans atMark
  have pBound : p∈Icc 0 (2*π) := ⟨bnd.1.trans hp.1,hp.2.trans bnd.2.2.1⟩
  have pEnd : p=arcLo z i ∨ p=arcHi z i := by
    by_cases aa : p=arcLo z i
    · exact Or.inl aa
    by_cases bb : p=arcHi z i
    · exact Or.inr bb
    have inner : p∈Ioo (arcLo z i) (arcHi z i) :=
      ⟨lt_of_le_of_ne hp.1 (fun e => aa e.symm),lt_of_le_of_ne hp.2 bb⟩
    rcases edge_param_eq_or_wrap D pBound (markAngle_range w j) pEdge with eqp|⟨eqp,_⟩
    · rw [eqp] at inner
      exact (mark_not_in_open_arc w i j inner).elim
    · rw [eqp] at inner
      exact ((not_lt_of_ge bnd.2.2.1) inner.2).elim
  let K := (D.repoint (outsideArcCut z i)).offset
  let P (x : ℝ) := K (halfPoint e x)
  let Q (x : ℝ) := K (halfPoint f x)
  have Pc : ContinuousOn P (Icc 0 1) :=
    (recut_cont D w i).comp (halfPoint_cont e).continuousOn ep
  have Qc : ContinuousOn Q (Icc 0 1) :=
    (recut_cont D w i).comp (halfPoint_cont f).continuousOn fp
  have pR : P 1=p-outsideArcCut z i+2*π := by unfold P K; rw [← pEq,recut_angle D w hp]
  have sR : P (1/2)=s-outsideArcCut z i+2*π := by
    unfold P K
    rw [← sEq,recut_angle D w ⟨hs.1.le,hs.2.le⟩]
  have tR : Q (1/2)=t-outsideArcCut z i+2*π := by
    unfold Q K
    rw [← tEq,recut_angle D w ⟨ht.1.le,ht.2.le⟩]
  have endSame : P 1=Q 1 := congrArg K shared
  have ss : (P 1<P (1/2) ∧ P 1<Q (1/2)) ∨ (P (1/2)<P 1 ∧ Q (1/2)<P 1) := by
    rw [pR,sR,tR]
    rcases pEnd with h|h
    · exact Or.inl ⟨by linarith only [h,hs.1],by linarith only [h,ht.1]⟩
    · exact Or.inr ⟨by linarith only [h,hs.2],by linarith only [h,ht.2]⟩
  have incl : Icc (1/2:ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  obtain ⟨a,ha,b,hb,angle⟩ := common_strict_level (by norm_num : (1/2:ℝ)<1)
    (Pc.mono incl) (Qc.mono incl) endSame ss
  have eA : halfPoint e a ∈ stroke (left e) (right e) := by
    rw [stroke_formula]; exact ⟨a,⟨by linarith [ha.1],ha.2.le⟩,rfl⟩
  have fB : halfPoint f b ∈ stroke (left f) (right f) := by
    rw [stroke_formula]; exact ⟨b,⟨by linarith [hb.1],hb.2.le⟩,rfl⟩
  have physical : halfPoint e a=halfPoint f b := by
    let E := D.repoint (outsideArcCut z i)
    have h₀ := E.edge_offset (stroke_frontier (exposed_cut eh) eA)
    have h₁ := E.edge_offset (stroke_frontier (exposed_cut fh) fB)
    exact h₀.symm.trans ((congrArg E.edge angle).trans h₁)
  have same : right e=right f := rfl
  have ne : left e≠left f := by
    intro h
    have v := congrArg Subtype.val h
    change Sum.inl (triAt e.val)=Sum.inl (triAt f.val) at v
    exact Bool.false_ne_true (congrArg (fun q : Tri => q.2) (Sum.inl.inj v))
  have A : (graph V).Joins e (right e) (left e) := Or.inr ⟨rfl,rfl⟩
  have B : (graph V).Joins f (right e) (left f) := Or.inr ⟨rfl,same.symm⟩
  have contact := stroke_corner A B ne
  rw [stroke_symm] at eA fB
  have eqA : halfPoint e a=actual (right e) := by
    apply contact
    exact ⟨eA,by rw [same,physical]; exact fB⟩
  have eq1 : halfPoint e a=halfPoint e 1 := by rw [eqA,halfPoint,step_one]
  exact ha.2.ne (halfPoint_inj e eq1)

#print axioms recut_angle
#print axioms halfTagsJump_actual

end MarkedBoundary
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
