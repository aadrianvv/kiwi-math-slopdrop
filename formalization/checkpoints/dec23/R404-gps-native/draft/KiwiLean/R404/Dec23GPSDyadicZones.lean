import KiwiLean.R404.Dec23GPSAnnularPivots
import KiwiLean.R404.Dec23GPSIndependentAnnuli

/-! Exact disjointness and four-factor probability at a GPS annular pivot.
A site j in shell [d,2d] sees a ball of radius floor(d/8); the true initial
box, this second ball, and the outer annulus beyond 4d have disjoint
supports, also missing j's own activation. All four factors use the same
two physical fields, not independent copies artificially attached to tests. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def armZone (i : Site) (s t : ℕ) : PairEvent := {p | wildcard i s t p.1 p.2}
def firing (i : Site) : PairEvent := {p | p.2 i=true}

theorem finite_band (i : Site) (s t : ℕ) : (band i s t).Finite := (finite_boxAround i t).subset sdiff_subset

theorem read_band (i : Site) (s t : ℕ) : twoReads (band i s t) (armZone i s t) :=
  fun _ _ e f => wildcard_local e f
theorem read_firing (i : Site) : twoReads {i} (firing i) :=
  fun _ _ _ e => congrArg (·=true) (e (mem_singleton i)) |>.to_iff

theorem mesh_halo {j : Site} {d s t : ℕ} (big : 16≤d) (lo : d≤latticeDist 0 j)
    (hi : latticeDist 0 j≤2*d) (inner : 2*s≤d) (outer : 4*d<t) :
    let h:=d/8
    boxAround j (h+1)⊆boxAround 0 t \ {0} ∧
    (∀n:Fin 6,Disjoint (boxAround j (h+1)) ({Clock.neighbor n}∪{z|latticeDist 0 z=t})) ∧
    Disjoint (boxAround j h) (boxAround 0 s) := by
  intro h
  have B {z : Site} (a : z∈boxAround j (h+1)) : 1<latticeDist 0 z ∧ latticeDist 0 z<t := by
    have H₁:=latticeDist_triangle 0 j z
    have H₂:=latticeDist_triangle 0 z j
    rw [latticeDist_comm z j] at H₂
    change latticeDist j z≤d/8+1 at a
    omega
  refine ⟨fun z hz => ⟨(B hz).2.le,fun mem => (B hz).1.not_ge (by
    rw [mem_singleton_iff.mp mem,latticeDist_self];omega)⟩,fun n=>disjoint_left.mpr (fun z hz no=>?_),
    disjoint_left.mpr (fun z zj zi => ?_)⟩
  · rcases no with center|shell
    · exact (B hz).1.not_ge ((mem_singleton_iff.mp center).symm ▸ adjacent_latticeDist_le_one (Clock.neighbor_adjacent n))
    · exact (B hz).2.ne shell
  · have H:=latticeDist_triangle 0 z j
    rw [latticeDist_comm z j] at H
    change latticeDist j z≤d/8 at zj
    change latticeDist 0 z≤s at zi;omega

theorem four_zones {j : Site} {d s t : ℕ} (big : 16≤d) (low : d≤latticeDist 0 j)
    (high : latticeDist 0 j≤2*d) (p q : Bias) :
    let h:=d/8
    let P:=((siteLaw p).prod (siteLaw q)).real
    P (((firing j ∩ armZone 0 s h)∩armZone j 0 h)∩ armZone 0 (4*d) t)=
      q.val*P (armZone 0 s h)*P (armZone j 0 h)*P (armZone 0 (4*d) t) := by
  intro h P
  let J : Set Site:={j}
  let I:=band 0 s h
  let K:=band j 0 h
  let O:=band 0 (4*d) t
  have ji : Disjoint J I := disjoint_left.mpr (fun z hz zi=> by
    obtain rfl:=mem_singleton_iff.mp hz
    have :=(show latticeDist 0 z≤d/8 from zi.1);omega)
  have jk : Disjoint J K := disjoint_left.mpr (fun z hz zk=> by
    obtain rfl:=mem_singleton_iff.mp hz;exact zk.2 (by simp [boxAround,latticeDist_self]))
  have jo : Disjoint J O := disjoint_left.mpr (fun z hz zo=> by
    obtain rfl:=mem_singleton_iff.mp hz;exact zo.2 (show latticeDist 0 z≤4*d by omega))
  have ik : Disjoint I K := disjoint_left.mpr (fun z zi zk => by
    have a : latticeDist 0 z≤d/8:=zi.1;have b : latticeDist j z≤d/8:=zk.1
    have c := latticeDist_triangle 0 z j;rw [latticeDist_comm z j] at c;omega)
  have io : Disjoint I O := disjoint_left.mpr (fun z zi zo => zo.2 ((show latticeDist 0 z≤d/8 from zi.1).trans (by omega)))
  have ko : Disjoint K O := disjoint_left.mpr (fun z zk zo=>zo.2 (show latticeDist 0 z≤4*d by
    have a : latticeDist j z≤d/8:=zk.1;have b:=latticeDist_triangle 0 j z;omega))
  have jj : J.Finite := finite_singleton _
  have fJ : P (firing j)=q.val := by
    have meas : MeasurableSet {w:Config|w j=true} := (measurable_pi_apply j) (measurableSet_singleton true)
    change ((siteLaw p).prod (siteLaw q)).real (Prod.snd ⁻¹' {w:Config|w j=true})=_
    rw [←map_measureReal_apply measurable_snd meas,Measure.map_snd_prod,measure_univ,one_smul]
    change (siteLaw q).real ((fun w=>w j) ⁻¹' ({true}:Set Bool))=_
    rw [←map_measureReal_apply (measurable_pi_apply j) (measurableSet_singleton true),siteLaw,Measure.infinitePi_map_eval,
      bernoulliMeasure_real_apply q (measurableSet_singleton true)]
    simp
  have one:=disjoint_pair_price p q jj (finite_band 0 s h) ji (read_firing j) (read_band 0 s h)
  have rest:=three_zone_price p q (jj.union (finite_band 0 s h)) (finite_band j 0 h) (finite_band 0 (4*d) t)
    (disjoint_union_left.mpr ⟨jk,ik⟩) (disjoint_union_left.mpr ⟨jo,io⟩) ko (twoReads_inter (read_firing j) (read_band 0 s h))
    (read_band j 0 h) (read_band 0 (4*d) t)
  exact rest.trans (by change P (firing j∩armZone 0 s h)*_*_=_
                       rw [one,fJ])
#print axioms mesh_halo
#print axioms four_zones
end KiwiLean.R404.Triangular.GPSLocal
