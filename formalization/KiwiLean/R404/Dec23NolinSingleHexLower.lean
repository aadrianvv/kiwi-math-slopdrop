import KiwiLean.R404.Dec23NolinCharacteristicWindow
import KiwiLean.R404.Dec23SingleHexDiskClock
import KiwiLean.R404.Dec23EuclideanMaxRadius
/-! Critical lower bound for Nolin's *ordered*, uncolored-endpoint
four arms out of one hexagon. The cyclic order is not discarded
in this direction. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory
open scoped ENNReal Classical Topology BigOperators
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Clock

private def wrap (a b c d:Fin 6) : Fin 4 :=
  if 4≤a.val then 0 else if 4≤b.val then 1 else if 4≤c.val then 2 else if 4≤d.val then 3 else 0

/- On the physical six directions the rhombus midpoint scan starts
at south-west; its order differs from the native angular order only
by cyclic rotation, including when a pair of directions is absent. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem native_order : ∀a b c d:Fin 6,a<b→b<c→c<d→
    ∀i j:Fin 4,i<j →
    rimKey 1 (neighbor (![a,b,c,d] (i+wrap a b c d))) <
    rimKey 1 (neighbor (![a,b,c,d] (j+wrap a b c d))) := by decide

private def turn (k:Fin 4) : Equiv.Perm (Fin 4):=Equiv.addRight k

private theorem turn_cyclic (k:Fin 4) :
    ∃n:ℕ,∀i:Fin 4,((turn k) i).val=(i.val+n)%4 := ⟨k.val,fun _=>rfl⟩

private theorem color_turn : ∀(first:Bool)(i k:Fin 4),
    parityColor first (i+k) = alternatingFour.val (i+(k+(if first then 0 else 1))) := by decide

private theorem near_layer (i:Fin 6):siteRadius (neighbor i)=1 := by fin_cases i <;>rfl

theorem single_disk_subset_alternating_word {t:ℕ} (ht:2≤t) :
    alternating (diskExit (2*(t:ℝ))) ⊆ relaxedEvent alternatingFour 0 t := by
  rintro ω ⟨A⟩
  let k:=wrap (A.direction 0) (A.direction 1) (A.direction 2) (A.direction 3)
  let e:=turn k
  let O:={v:Site|siteRadius v<t}
  have localize (i:Fin 4) :
      ∃u v:Site, adjacent u v ∧ siteRadius u+1=t ∧ siteRadius v=t ∧
        ∃P:latticeWalkGraph.Walk (neighbor (A.direction i)) u,P.IsPath ∧
          ∀q∈P.support,q∈A.region i ∧ siteRadius q<t := by
    obtain ⟨endSite,he,w⟩:=A.reaches i
    have begin:neighbor (A.direction i)∈O := by change siteRadius _<t;rw [near_layer];omega
    have endOut:endSite∉O := by
      intro h
      have hh:siteRadius endSite<t:=h
      have h':(siteRadius endSite:ℝ)<t:=by exact_mod_cast hh
      linarith only [euclideanRadius_le_two_siteRadius endSite,show 2*(t:ℝ)≤euclideanRadius endSite from he,h']
    rcases w.stay_or_first_exit begin with stay|⟨u,v,path,adj,_,out⟩
    · exact (endOut stay.target_mem.2).elim
    have ul:siteRadius u<t:=path.target_mem.2
    have vl:t≤siteRadius v:=le_of_not_gt out
    have step:=adjacent_siteRadius_le adj
    obtain ⟨P,good⟩:=LatticeWalkGraph.walk_with_support path
    exact ⟨u,v,adj,by omega,by omega,P.bypass,P.bypass_isPath,fun q h=>good q (P.support_bypass_subset_support h)⟩
  choose u v edge radU radV P simple good using localize
  let col:=turn (k+(if A.first then 0 else 1))
  have table: A.direction=![A.direction 0,A.direction 1,A.direction 2,A.direction 3] := by ext i;fin_cases i <;>rfl
  have order (i j:Fin 4)(h:i<j):
      rimKey 1 (neighbor (A.direction (e i))) < rimKey 1 (neighbor (A.direction (e j))) := by
    have T:=native_order _ _ _ _ (A.ordered (show (0:Fin 4)<1 by decide))
      (A.ordered (show (1:Fin 4)<2 by decide)) (A.ordered (show (2:Fin 4)<3 by decide)) i j h
    change rimKey 1 (neighbor (A.direction (i+k))) < rimKey 1 (neighbor (A.direction (j+k)))
    simpa only [k,←table] using T
  refine ⟨{
    rot:=col
    cyclic:=turn_cyclic _
    a:=fun _=>0
    x:=fun i=>neighbor (A.direction (e i))
    y:=fun i=>u (e i)
    b:=fun i=>v (e i)
    first:=fun i=>⟨rfl,neighbor_adjacent _,near_layer _⟩
    last:=fun i=>⟨radV _,edge _,radU _⟩
    order:=?_
    path:=fun i=>P (e i)
    simple:=fun i=>simple _
    disjoint:=?_
    colored:=?_ }⟩
  · intro i j h
    simpa only [zero_add,Nat.mul_zero,Nat.zero_add] using order i j h
  · intro i j ne
    exact Set.disjoint_left.mpr fun q hi hj=>Set.disjoint_left.mp (A.disjoint (e.injective.ne ne)) (good _ q hi).1 (good _ q hj).1
  intro i q h
  obtain ⟨reg,low⟩:=good _ q h
  obtain ⟨ne,H⟩:=A.colored _ q reg
  have zero:0<siteRadius q := by
    by_contra! h
    apply ne
    rcases q with ⟨x,y⟩
    change max x.natAbs y.natAbs ≤ 0 at h
    have hxy:=max_le_iff.mp h
    exact Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hxy.1))
      (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hxy.2))
  exact ⟨zero,low,H.trans (color_turn A.first i k)⟩

theorem critical_ordered_lower_of_disk {T:ℝ→Set Site} {C d:ℝ} (disk:DiskInput T C d) :
    ∃a:ℝ,0<a ∧ ∀ᶠ t:ℕ in atTop,
      a ≤ weight critical alternatingFour 0 t*(t:ℝ)^(5/4:ℝ) := by
  have lim:=disk.center.dilate (b:=2) (by norm_num)
  have dn:=disk.positive
  have ap:0<d/(2:ℝ)^(5/4:ℝ):=by positivity
  refine ⟨(d/(2:ℝ)^(5/4:ℝ))/2,half_pos ap,?_⟩
  filter_upwards [(lim.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_nhds (half_lt_self ap)),
    eventually_ge_atTop (2:ℕ)] with t bound ht
  change _ ≤ (siteLaw critical).real (relaxedEvent alternatingFour 0 t)*(t:ℝ)^(5/4:ℝ)
  exact bound.le.trans (mul_le_mul_of_nonneg_right
    (measureReal_mono (μ:=siteLaw critical) (single_disk_subset_alternating_word ht) (measure_ne_top _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

#print axioms single_disk_subset_alternating_word
#print axioms critical_ordered_lower_of_disk
end KiwiLean.R404.Triangular.Nolin