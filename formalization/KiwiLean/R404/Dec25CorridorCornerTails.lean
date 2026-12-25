import KiwiLean.R404.Dec25CorridorArmCylinder
import KiwiLean.R398.HalfRingBoxArm

/-! Any discrepancy between a genuinely alternating ordered annular arm
and the ability to extend it to its free center incurs a one-arm event
from a FIXED 100-site corner neighborhood to macroscopic distance. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Clock KiwiLean.R398.Arm
open scoped Classical

private def corner (s:ℕ)(v:Bool×Bool):Site :=
  (if v.1 then ((s:ℤ)+1) else -((s:ℤ)+1),if v.2 then ((s:ℤ)+1) else -((s:ℤ)+1))

private theorem corner_hit {s:ℕ}{x:Site}(rad:latticeDist 0 x=s+1)
    (miss:¬min x.1.natAbs x.2.natAbs+100<s+1):
    ∃v,x∈boxAround (corner s v) 100 :=by
  simp [latticeDist,siteRadius] at rad
  refine ⟨(decide (0≤x.1),decide (0≤x.2)),?_⟩
  simp [corner,boxAround,latticeDist,siteRadius]
  split_ifs <;> omega

theorem microscopic_corner_tails {ε:ℝ}(p:0<ε):
    ∃B:ℕ,1≤B ∧ ∀{R:ℝ}{s:ℕ},2*((s:ℝ)+2+B)<R→
      ∃E:Set Config,MeasurableSet E ∧ (siteLaw critical).real E≤ε ∧
        ∀ (u:Config)(A:InnerOrdered s {q|R≤euclideanRadius q} u),u∉E →
         ∀i,min (A.start i).1.natAbs (A.start i).2.natAbs+100<s+1 :=by
  have ep:0<ε/8:=by positivity
  obtain ⟨k,_,white⟩:=critical_boxArm_small _ ep
  obtain ⟨l,_,black⟩:=critical_boxArmBlack_small _ ep
  let B:=max 1 (max (k*100) (l*100))
  refine ⟨B,le_max_left ..,fun {R s} space=>?_⟩
  let E i:=BoxArm (corner s i) 100 B ∪ BoxArmBlack (corner s i) 100 B
  refine ⟨⋃i,E i,MeasurableSet.iUnion (fun _=>(boxArm_measurable ..).union
    (KiwiLean.R398.measurable_flipColors (boxArm_measurable ..))),?_,?_⟩
  · have cost (i): (siteLaw critical).real (E i)≤ε/8+ε/8:=
      (measureReal_union_le ..).trans (add_le_add (white _ _ _ (by decide)
        ((le_max_left ..).trans (le_max_right ..))) (black _ _ _ (by decide)
         ((le_max_right ..).trans (le_max_right ..))))
    apply ((measureReal_iUnion_fintype_le E).trans (Finset.sum_le_sum fun i _=>cost i)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    push_cast
    linarith
  intro u A clean i
  by_contra miss
  obtain ⟨j,hj⟩:=corner_hit (A.rim i) miss
  obtain ⟨z,far,walk⟩:=A.walk i
  have out:z∉boxAround (corner s j) B:=by
    intro hz
    have d:latticeDist 0 (corner s j)=s+1:=by
      simp [corner,latticeDist,siteRadius];split_ifs <;> omega
    have bd:=(latticeDist_triangle 0 (corner s j) z).trans
      (Nat.add_le_add (le_refl _) (show latticeDist _ _≤B from hz))
    rw [d] at bd
    have le:(latticeDist 0 z:ℝ)≤s+1+(B:ℝ):=by exact_mod_cast bd
    change R≤euclideanRadius z at far
    linarith only [euclideanRadius_le_two_latticeDist_zero z,le,space,far]
  apply clean
  refine mem_iUnion.mpr ⟨j,?_⟩
  cases eq:parityColor A.phase i
  · exact Or.inr ⟨_,hj,_,out,walk.mono fun _ hz=>by
      change (!u _)=true
      rw [(A.color i _ hz).2,eq];rfl⟩
  exact Or.inl ⟨_,hj,_,out,walk.mono fun _ hz=>(A.color i _ hz).2.trans eq⟩

#print axioms microscopic_corner_tails
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
