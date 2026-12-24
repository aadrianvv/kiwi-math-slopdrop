import KiwiLean.R404.Dec24OrdinaryRoundArms
import KiwiLean.R404.Dec24PhysicalDiskCircles
/-! Unordered polychromatic six arms in the domains bounded by DGLZ's
literal discrete Euclidean circles: first hit of the exterior and last exit
from the interior convert unrounded metric arms to colored hexagons entirely
within the prescribed annulus.  No color is prescribed to a missing outside
hexagon; the first and last actual inside tiles both carry the path color. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Function Clock
open scoped ENNReal Topology

def hexSix (I O:Set Site) : Set Config := {ω| ∃ (colors:Six→Bool) (V:Six→Set Site),
  (∃ i,colors i=true) ∧ (∃ i,colors i=false) ∧ Pairwise (Disjoint on V) ∧
  (∀ i x,x∈V i→ω x=colors i) ∧ ∀ i, ∃ a x y b:Site,
    a∈I ∧ b∉O ∧ adjacent a x ∧ adjacent y b ∧ Walk (V i ∩ (O \ I)) x y}

private theorem clip_hex {I O V:Set Site} (sub:I⊆O)
    (room:∀ x∈I,∀ y,adjacent x y→y∈O) {a b:Site}
    (walk:Walk V a b)(start:a∈I)(finish:b∉O):
    ∃ c x y d:Site,c∈I ∧ d∉O ∧ adjacent c x ∧ adjacent y d ∧ Walk (V∩(O \ I)) x y := by
  rcases walk.stay_or_first_exit (D:=O) (sub start) with all|⟨y,d,pre,ed,_,outside⟩
  · exact (finish all.target_mem.2).elim
  have yout:y∉I:=fun mem=>outside (room y mem d ed)
  rcases pre.symm.stay_or_first_exit (D:=Iᶜ) yout with all|⟨x,c,inside,ex,_,cin⟩
  · exact (all.target_mem.2 start).elim
  have cI:c∈I := by simpa only [mem_compl_iff,not_not] using cin
  refine ⟨c,x,y,d,cI,outside,adjacent_symm ex,ed,inside.symm.mono ?_⟩
  rintro z ⟨⟨inV,inO⟩,notI⟩
  exact ⟨inV,inO,notI⟩

/-- For every fixed sufficiently small a, six native physical arms across
(a,1) force six *unordered* DGLZ arms across their C_(2aR) and C_(R/2)
on every sufficiently fine mesh. Region disjointness and colors are preserved. -/
theorem six_in_published_hex {D:ℝ→Set Site}{C a:ℝ}(domains:DiskDomains D C)
    (ap:0<a)(small:a<1/8):∀ᶠ R:ℝ in atTop,
    mixedRound R (scaledEquilateral R 0) a 1 ⊆ hexSix (D ((2*a)*R)) (D ((1/2:ℝ)*R)) := by
  have top (b:ℝ)(bp:0<b):Tendsto (fun R:ℝ=>b*R) atTop atTop:=tendsto_id.const_mul_atTop bp
  have tI:=top (2*a) (by positivity)
  have tO:=top (1/2) (by norm_num)
  have tg:=top (1/2-2*a) (by linarith)
  filter_upwards [tI.eventually domains.inner,tI.eventually domains.outer,
    tO.eventually domains.inner,tO.eventually domains.outer,
    (top a ap).eventually_gt_atTop C,tO.eventually_gt_atTop C,tg.eventually_gt_atTop (2*C+1),
    eventually_gt_atTop (0:ℝ)] with R iIn iOut oIn oOut iMargin oMargin gap rp
  have sub:D ((2*a)*R) ⊆ D ((1/2:ℝ)*R):=by
    intro x h
    apply oIn
    nlinarith only [iOut x h,gap]
  have edges (x:Site)(hx:x∈D ((2*a)*R))(y:Site)(e:adjacent x y):y∈D ((1/2:ℝ)*R):=by
    apply oIn
    nlinarith only [iOut x hx,adjacent_euclideanRadius_le e,gap]
  rintro ω ⟨colors,V,ct,cf,dis,col,arms⟩
  refine ⟨colors,V,ct,cf,dis,col,?_⟩
  intro i
  obtain ⟨A,x,y,B,ha,hb,inner,outer,ax,yb,path⟩:=arms i
  change dist (scaledEquilateral R A) (scaledEquilateral R 0) ≤ a at inner
  change 1 ≤ dist (scaledEquilateral R B) (scaledEquilateral R 0) at outer
  rw [dist_scaledEquilateral_eq rp,sub_zero] at inner outer
  have aI:A∈D ((2*a)*R):=by
    apply iIn
    nlinarith only [(div_le_iff₀ rp).mp inner,iMargin]
  have bO:B∉D ((1/2:ℝ)*R):=by
    intro bad
    nlinarith only [(le_div_iff₀ rp).mp outer,oMargin,oOut B bad]
  have internal:Walk (V i) x y:=path.mono inter_subset_left
  exact clip_hex sub edges (((Walk.refl ha).tail ax internal.1).trans (internal.tail yb hb)) aI bO
#print axioms six_in_published_hex
end KiwiLean.R404.Triangular.OrdinaryArms
