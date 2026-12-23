import KiwiLean.R404.Dec23FixedCellArmGate
import KiwiLean.R404.TriangularEuclideanArmConditioning
/-! Proper circular annuli for calibrating the normalization of the *ordinary* critical one-arm measures. The disk is fixed around o, not recentered at each observed lattice vertex. The shell's microscopic boundary costs at most one on the raw lattice. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal NNReal Classical

def firstDiskBoard (o:PhysicalPlane)(B:ℝ):Set Site:={z|dist (equilateral z) o<B}
def criticalAreaCellMean (W:Finset Site)(o:PhysicalPlane)(B:ℝ):ℝ:=
  (∑z∈W,shortcutUniformProduct.real {v|firstRimGate (firstDiskBoard o B) v z})/W.card

theorem plane_neighbor_step {u v:Site}(h:adjacent u v):dist (equilateral u) (equilateral v)=1:=by
  rw [dist_comm,dist_eq_norm,←equilateral_sub_eq]
  exact euclideanRadius_sub_of_adjacent h

theorem physical_disk_gate_sandwich {o:PhysicalPlane}{B a:ℝ}{z:Site}(a0:0≤a)(sz:a<B)(loc:dist (equilateral z) o≤a):
    diskProb (B+a)≤shortcutUniformProduct.real {v|firstRimGate (firstDiskBoard o B) v z} ∧
    shortcutUniformProduct.real {v|firstRimGate (firstDiskBoard o B) v z}≤diskProb (B-a-1):=by
  let D:=firstDiskBoard o B
  have Bp:0<B:=a0.trans_lt sz
  have start:z∈D:=loc.trans_lt sz
  have lower:siteArmFlag critical (B+a) z⊆{v|firstRimGate D v z}:=by
    intro v h
    obtain ⟨y,path,far⟩:=flag_has_frame_path (add_pos_of_pos_of_nonneg Bp a0) (frame:=univ) (fun _ _=>mem_univ _) h
    have P:Walk (openSites (shortcutThresholdConfig critical v)) z y:=path.mono inter_subset_left
    rcases P.stay_or_first_exit start with inside|⟨u,w,uPath,uw,_wo,wd⟩
    · have h:dist (equilateral y) o<B:=inside.target_mem.2
      have T:=dist_triangle (equilateral z) o (equilateral y)
      rw [dist_comm o (equilateral y)] at T
      linarith only [h,loc,T,far]
    · exact ⟨u,w,uPath,uw,wd⟩
  have upper:{v|firstRimGate D v z}⊆siteArmFlag critical (B-a-1) z:=by
    rintro v ⟨u,w,P,adj,out⟩
    apply flag_of_path_to_distance (P.mono inter_subset_left)
    have D':B≤dist (equilateral w) o:=le_of_not_gt out
    have d:=plane_neighbor_step adj
    have T:=dist_triangle (equilateral w) (equilateral u) o
    have S:=dist_triangle (equilateral u) (equilateral z) o
    rw [dist_comm (equilateral w) (equilateral u)] at T
    rw [dist_comm (equilateral u) (equilateral z)] at S
    linarith only [D',d,T,S,loc]
  have L:=measureReal_mono (μ:=shortcutUniformProduct) lower (measure_ne_top _ _)
  have H:=measureReal_mono (μ:=shortcutUniformProduct) upper (measure_ne_top _ _)
  rw [siteArmFlag_marginal] at L H
  exact ⟨L,H⟩

theorem critical_disk_area_mean_bounds (W:Finset Site)(h:W.Nonempty)(o:PhysicalPlane){B a:ℝ}
    (a0:0≤a)(sz:a<B)(loc:∀z∈W,dist (equilateral z) o≤a):
    diskProb (B+a)≤criticalAreaCellMean W o B ∧ criticalAreaCellMean W o B≤diskProb (B-a-1):=by
  have cp:0<(W.card:ℝ):=Nat.cast_pos.mpr (Finset.card_pos.mpr h)
  let f:=fun z:Site=>shortcutUniformProduct.real {v|firstRimGate (firstDiskBoard o B) v z}
  have lo:∑_z∈W,diskProb (B+a)≤∑z∈W,f z:=Finset.sum_le_sum fun z hz=>(physical_disk_gate_sandwich a0 sz (loc z hz)).1
  have hi:∑z∈W,f z≤∑_z∈W,diskProb (B-a-1):=Finset.sum_le_sum fun z hz=>(physical_disk_gate_sandwich a0 sz (loc z hz)).2
  simp only [Finset.sum_const,nsmul_eq_mul] at lo hi
  change _≤(∑z∈W,f z)/(W.card:ℝ) ∧ (∑z∈W,f z)/(W.card:ℝ)≤_
  constructor
  · rw [le_div_iff₀ cp,mul_comm];exact lo
  · rw [div_le_iff₀ cp,mul_comm];exact hi

#print axioms physical_disk_gate_sandwich
#print axioms critical_disk_area_mean_bounds
end KiwiLean.R404.Triangular.RecordCross
end
