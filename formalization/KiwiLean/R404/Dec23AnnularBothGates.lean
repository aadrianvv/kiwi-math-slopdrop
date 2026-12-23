import KiwiLean.R404.Dec23DefectDyadicPrice
/-! Gates on both sides of any annular pivotal. The real original k+2
disjoint arms survive in each unaffected concentric subannulus, no
matter which forcing value realized the original global event. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function MeasureTheory Pivotal RectPivotal GPSLocal
open scoped ENNReal Classical BigOperators

def clip_outer_bundle {ι:Type*}{U:ι→Set Site}{c:Site}{r u T:ℕ}(W:ColorArmBundle ι U c r T)
    (ru:r≤u)(small:u<T):ColorArmBundle ι U c r u:=by
  have cut(i:ι):∃b,latticeDist c b=u ∧ Walk (W.region i∩boxAround c u) (W.source i) b:=by
    apply walk_first_hit_radius_prefix (W.walk i)
    · exact (show latticeDist c (W.source i)≤r from W.starts i).trans ru
    · intro d
      have hh:latticeDist c (W.target i)≤u:=d
      rw [W.ends] at hh
      omega
  choose b far path using cut
  refine ⟨fun i=>W.region i∩boxAround c u,W.source,b,?_,?_,W.starts,far,path⟩
  · intro i j ne;exact (W.disjoint ne).mono inter_subset_left inter_subset_left
  · intro i z h;exact ⟨(W.colored i h.1).1,h.2⟩

theorem clip_inner_gate {c y:Site}{k r u T:ℕ}{w:Config}{d:Bool}(yes:shellArms k (update w y d) c r T)
    (ru:r≤u)(small:u<T)(dist:u<latticeDist c y):shellArms k w c r u:=by
  obtain ⟨W⟩:=yes
  apply (shell_reads k c r u (update w y d) w ?_).mp (show _ from ⟨clip_outer_bundle W ru small⟩)
  intro z hz
  have ne:z≠y:=by intro e;rw [e] at hz;exact dist.not_ge hz.1
  exact Function.update_of_ne ne _ _

theorem clip_outer_gate {c y:Site}{k r s T:ℕ}{w:Config}{d:Bool}(yes:shellArms k (update w y d) c r T)
    (rs:r<s)(sT:s≤T)(dist:latticeDist c y<s):shellArms k w c s T:=by
  obtain ⟨W⟩:=yes
  let Q:=recut W rs sT
  let G:ColorArmBundle (Fin k⊕Fin 2) (fun i=>pivotalColors (update w y d) i∩(boxAround c (s-1))ᶜ) c s T:=by
    refine {Q with colored:=?_}
    intro i z h
    obtain ⟨⟨⟨col,_⟩,out⟩,inT⟩:=Q.colored i h
    exact ⟨⟨col,out⟩,inT⟩
  apply (shell_reads k c s T (update w y d) w ?_).mp (show _ from ⟨G⟩)
  intro z hz
  have ne:z≠y:=by intro e;apply hz.2;rw [e];change latticeDist c y≤s-1;omega
  exact Function.update_of_ne ne _ _

theorem annular_gated_local_price {c x:Site}{k r T t u s:ℕ}{b:Bool}(p:Icc (0:ℝ) 1)
    (ru:r≤u)(uT:u<T)(rs:r<s)(sT:s≤T)(inner:u+t<latticeDist c x)(outer:latticeDist c x+t<s)
    {E L:Set Config}(yes:∀w∈E,shellArms k (update w x b) c r T)(sub:E⊆L)(read:ReadsSites (boxAround x t) L):
    (siteLaw p).real E≤phaseCost p k c r u*(siteLaw p).real L*phaseCost p k c s T:=by
  let U:=boxAround c u∩(boxAround c (r-1))ᶜ
  let V:=boxAround c T∩(boxAround c (s-1))ᶜ
  have uv:Disjoint U V:=by
    apply disjoint_left.mpr
    intro y h hy
    exact hy.2 ((show latticeDist c y≤u from h.1).trans (by omega))
  have xv:Disjoint (boxAround x t) V:=by
    apply disjoint_left.mpr
    intro y hy far
    exact far.2 ((latticeDist_triangle c x y).trans (by have d:latticeDist x y≤t:=hy;omega))
  have inc:E⊆(phaseEvent k c r u∩L)∩phaseEvent k c s T:=by
    intro w h
    exact ⟨⟨clip_inner_gate (yes w h) ru uT (by omega),sub h⟩,clip_outer_gate (yes w h) rs sT (by omega)⟩
  apply (measureReal_mono inc (measure_ne_top _ _)).trans_eq
  exact measureReal_inter_three_of_reads p ((finite_boxAround c u).subset inter_subset_left) (finite_boxAround x t)
    ((finite_boxAround c T).subset inter_subset_left) ((box_disjoint' inner).mono_left inter_subset_left) uv xv (shell_reads k c r u) read (shell_reads k c s T)

theorem annular_inner_local_price {c x:Site}{k r T t u:ℕ}{b:Bool}(p:Icc (0:ℝ) 1)
    (ru:r≤u)(uT:u<T)(inner:u+t<latticeDist c x)
    {E L:Set Config}(yes:∀w∈E,shellArms k (update w x b) c r T)(sub:E⊆L)(read:ReadsSites (boxAround x t) L):
    (siteLaw p).real E≤phaseCost p k c r u*(siteLaw p).real L:=by
  have inc:E⊆phaseEvent k c r u∩L:=fun _ w=>⟨clip_inner_gate (yes _ w) ru uT (by omega),sub w⟩
  apply (measureReal_mono inc (measure_ne_top _ _)).trans_eq
  exact measureReal_inter_of_reads p ((finite_boxAround c u).subset inter_subset_left) (finite_boxAround x t)
    ((box_disjoint' inner).mono_left inter_subset_left) (shell_reads k c r u) read

theorem annular_outer_local_price {c x:Site}{k r T t s:ℕ}{b:Bool}(p:Icc (0:ℝ) 1)
    (rs:r<s)(sT:s≤T)(outer:latticeDist c x+t<s)
    {E L:Set Config}(yes:∀w∈E,shellArms k (update w x b) c r T)(sub:E⊆L)(read:ReadsSites (boxAround x t) L):
    (siteLaw p).real E≤(siteLaw p).real L*phaseCost p k c s T:=by
  have inc:E⊆L∩phaseEvent k c s T:=fun _ w=>⟨sub w,clip_outer_gate (yes _ w) rs sT (by omega)⟩
  apply (measureReal_mono inc (measure_ne_top _ _)).trans_eq
  apply measureReal_inter_of_reads p (finite_boxAround x t) ((finite_boxAround c T).subset inter_subset_left) _ read (shell_reads k c s T)
  apply disjoint_left.mpr
  intro y hy far
  exact far.2 ((latticeDist_triangle c x y).trans (by have d:latticeDist x y≤t:=hy;omega))

#print axioms clip_inner_gate
#print axioms clip_outer_gate
#print axioms annular_gated_local_price
#print axioms annular_inner_local_price
#print axioms annular_outer_local_price
end KiwiLean.R404.Triangular.ArmMenger