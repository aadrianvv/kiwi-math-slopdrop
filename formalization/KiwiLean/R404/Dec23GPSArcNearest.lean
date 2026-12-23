import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! No Jordan or Schönflies theorem is needed for this part. Trim a
parametrized embedded arc inside prescribed open end neighborhoods so that
both new ends are accessible by literal straight segments from the
complement of the same trimmed arc. End order is controlled, even for
spirals and arcs without well-defined end tangents. -/
noncomputable section
open Real Set Filter Metric Function
open scoped Topology
namespace KiwiLean.R404.GPSArc
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem nearest_access {K : Set X} (hc : IsCompact K) (hn : K.Nonempty) {y : X} (out : y ∉ K) :
    ∃ z ∈ K, (∀ v ∈ K, dist y z ≤ dist y v) ∧ openSegment ℝ z y ⊆ Kᶜ := by
  obtain ⟨z,zk,m⟩ := hc.exists_isMinOn hn (f:=fun a => dist y a) (continuous_const.dist continuous_id).continuousOn
  have n := isMinOn_iff.mp m
  refine ⟨z,zk,n,?_⟩
  rw [openSegment_symm,openSegment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩ bad
  have H := n _ bad
  rw [dist_left_lineMap,Real.norm_eq_abs,abs_of_pos ht.1] at H
  have pos : 0<dist y z := dist_pos.mpr (fun e : y=z => out (e.symm ▸ zk))
  exact (not_lt_of_ge H) ((mul_lt_mul_of_pos_right ht.2 pos).trans_eq (one_mul _))

omit [NormedSpace ℝ X] in
private theorem side_ball (g : C(unitInterval,X)) (inj : Injective g) {x : unitInterval}
    {U : Set X} (op : IsOpen U) (inn : g x∈U) {K : Set unitInterval} (cl : IsClosed K) (out : x∉K) :
    ∃ e>0, ball (g x) e ⊆ U ∩ (g '' K)ᶜ := by
  have O := op.inter (cl.isCompact.image g.continuous).isClosed.isOpen_compl
  apply Metric.isOpen_iff.mp O
  exact ⟨inn,fun ⟨p,hp,e⟩ => out (inj e ▸ hp)⟩

theorem accessible_trim (g : C(unitInterval,X)) (inj : Injective g)
    {U V : Set X} (oU : IsOpen U) (oV : IsOpen V) (u : g 0∈U) (v : g 1∈V) :
    ∃ a b : unitInterval, 0<a ∧ a<b ∧ b<1 ∧ g a∈U ∧ g b∈V ∧
      g 0 ∉ g '' Icc a b ∧ g 1 ∉ g '' Icc a b ∧
      openSegment ℝ (g a) (g 0) ⊆ (g '' Icc a b)ᶜ ∧
      openSegment ℝ (g b) (g 1) ⊆ (g '' Icc a b)ᶜ := by
  let m : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have lm : (0:unitInterval)<m := by change (0:ℝ)<1/2; norm_num
  have mr : m<(1:unitInterval) := by change (1/2:ℝ)<1; norm_num
  obtain ⟨s,sp,SB⟩ := side_ball g inj oU u (isClosed_Ici (a:=m)) (not_le.mpr lm)
  obtain ⟨t,tp,TB⟩ := side_ball g inj oV v (isClosed_Iic (a:=m)) (not_le.mpr mr)
  have L : (0:unitInterval) ∈ closure (Ioo 0 m) := by rw [closure_Ioo lm.ne];exact ⟨le_rfl,lm.le⟩
  have R : (1:unitInterval) ∈ closure (Ioo m 1) := by rw [closure_Ioo mr.ne];exact ⟨mr.le,le_rfl⟩
  obtain ⟨a,as',ha⟩ := mem_closure_iff_nhds.mp L _ (g.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ sp))
  obtain ⟨b,bt',hb⟩ := mem_closure_iff_nhds.mp R _ (g.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ tp))
  have as' : dist (g a) (g 0)<s := as'
  have bt' : dist (g b) (g 1)<t := bt'
  let K := g '' Icc a b
  have ab := ha.2.trans hb.1
  have C : IsCompact K := isCompact_Icc.image g.continuous
  have in0 : g a ∈ K := mem_image_of_mem _ ⟨le_rfl,ab.le⟩
  have in1 : g b ∈ K := mem_image_of_mem _ ⟨ab.le,le_rfl⟩
  have out0 : g 0 ∉ K := by rintro ⟨z,hz,e⟩; exact ha.1.not_ge ((inj e) ▸ hz.1)
  have out1 : g 1 ∉ K := by rintro ⟨z,hz,e⟩; exact hb.2.not_ge ((inj e) ▸ hz.2)
  obtain ⟨z0,⟨a',ha',rfl⟩,n0,k0⟩ := nearest_access C ⟨_,in0⟩ out0
  obtain ⟨z1,⟨b',hb',rfl⟩,n1,k1⟩ := nearest_access C ⟨_,in1⟩ out1
  have H := SB (show g a' ∈ ball (g 0) s by rw [mem_ball,dist_comm]; exact (n0 _ in0).trans_lt ((dist_comm _ _).trans_lt as'))
  have J := TB (show g b' ∈ ball (g 1) t by rw [mem_ball,dist_comm]; exact (n1 _ in1).trans_lt ((dist_comm _ _).trans_lt bt'))
  have l : a'<m := lt_of_not_ge (fun h => H.2 (mem_image_of_mem g h))
  have r : m<b' := lt_of_not_ge (fun h => J.2 (mem_image_of_mem g h))
  have sub : g '' Icc a' b' ⊆ K := image_mono (Icc_subset_Icc ha'.1 hb'.2)
  exact ⟨a',b',ha.1.trans_le ha'.1,l.trans r,hb'.2.trans_lt hb.2,H.1,J.1,
    fun yes => out0 (sub yes),fun yes => out1 (sub yes),k0.trans (compl_subset_compl.mpr sub),k1.trans (compl_subset_compl.mpr sub)⟩

#print axioms nearest_access
#print axioms accessible_trim
end KiwiLean.R404.GPSArc
