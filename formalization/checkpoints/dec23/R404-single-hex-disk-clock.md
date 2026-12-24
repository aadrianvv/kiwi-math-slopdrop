# R404 · single-hexagon alternating paths, actual critical disk-clock constant

Native Lean 4.35.0 replay: `lean -j1 -DwarningAsError=true --error=hasSorry --stdin`, exit 0. Standalone source: c3ad4ed39fc482c1e8732c257d28ab6ac5cbb3e4, `KiwiLean/R404/Dec23SingleHexDiskClock.lean`. Exact replay input SHA256: `9da6d26b89c283891cc88e0c4a6ce4e9962e1b1b2d4999d57f12764b68f8862f`.

The arm paths are simple and pairwise site-disjoint. They start at distinct cyclically ordered neighbors of the uncolored central hexagon, their colors alternate, and stay within the physical disk up to a site adjacent to its exterior. An actual first-exit witness and loop erasure imply the two set inclusions at radii differing by the bounded rim error plus one lattice spacing. The squeeze transfers the identical sharp constant. It does **not** assert that a finite rim contains the entire exterior or compare the square and disk probabilities without additional proof.

Explicit numerical premise: critical [Du–Gao–Li–Zhuang, Theorem 1.3](https://arxiv.org/abs/2205.15901), concerning the alternating four arms from one central hexagon. The proof does not identify this event with the differently defined mixed-order P4 event. No SLE asymptotic or GPS process theorem is newly proved, and the ranked cluster profile is not closed.

```text
'KiwiLean.R404.Triangular.PhysicalArm.far_to_single_hex' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PhysicalArm.single_hex_to_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PhysicalArm.center_clock_of_single_hex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R404.Triangular.PhysicalArm.disk_input_of_DGLZ' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The exact native input includes the original clock definitions and the original Sharp.shift theorem verbatim from true local sources; no formalized implication is substituted with a postulate.
```lean
import Mathlib
import KiwiLean.R404.TriangularReservoirScale
import KiwiLean.R398.CrosscutWalkScan
import KiwiLean.R398.TileBounds
import KiwiLean.R398.ArmDomain
namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Function
open scoped Classical
noncomputable section

/-- The basis vectors of the embedding are 1 and exp(iπ/3). -/
def neighbor : Fin 6 → Site := ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

theorem neighbor_adjacent (i : Fin 6) : adjacent 0 (neighbor i) := by
  fin_cases i <;> norm_num [neighbor,adjacent]

theorem neighbor_near (i : Fin 6) : euclideanRadius (neighbor i) ≤ 1 := by
  simpa only [euclideanRadius_zero,zero_add] using adjacent_euclideanRadius_le (neighbor_adjacent i)

theorem neighbor_injective : Injective neighbor := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [neighbor]

def parityColor (first : Bool) (i : Fin 4) : Bool :=
  if i.val % 2 = 0 then first else !first

structure Threads (ω : Config) (target : Set Site) where
  direction : Fin 4 → Fin 6
  ordered : StrictMono direction
  first : Bool
  region : Fin 4 → Set Site
  disjoint : Pairwise (Disjoint on region)
  colored : ∀ i, ∀ x ∈ region i, x ≠ 0 ∧ ω x = parityColor first i
  reaches : ∀ i, ∃ t ∈ target, Walk (region i) (neighbor (direction i)) t

def alternating (target : Set Site) : Set Config := {ω | Nonempty (Threads ω target)}

def weight (target : Set Site) : ℝ := (siteLaw critical).real (alternating target)


def diskExit (R : ℝ) : Set Site := {s | R ≤ euclideanRadius s}


end
end KiwiLean.R404.Triangular.Clock
namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

def Sharp (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun R : ℝ => f R * R^(5/4:ℝ)) atTop (𝓝 c)

theorem Sharp.shift {f : ℝ → ℝ} {c : ℝ} (H : Sharp f c) (a : ℝ) :
    Sharp (fun R => f (R+a)) c := by
  have shift : Tendsto (fun R : ℝ => R+a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have err : Tendsto (fun R : ℝ => a*(R+a)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp shift).const_mul a
  have ratio : Tendsto (fun R : ℝ => R/(R+a)) atTop (𝓝 1) := by
    have d : Tendsto (fun R : ℝ => 1-a*(R+a)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub err
    refine d.congr' ?_
    filter_upwards [shift.eventually (eventually_gt_atTop (0:ℝ))] with R pos
    change 0 < R+a at pos
    field_simp
    ring
  have ratio' : Tendsto (fun R : ℝ => (R/(R+a))^(5/4:ℝ)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using ratio.rpow_const (p := (5/4:ℝ)) (Or.inl one_ne_zero)
  unfold Sharp at H ⊢
  have p := (H.comp shift).mul ratio'
  rw [mul_one] at p
  refine p.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),shift.eventually (eventually_gt_atTop (0:ℝ))]
    with R rp pos
  change 0 < R+a at pos
  change f (R+a)*(R+a)^(5/4:ℝ)*(R/(R+a))^(5/4:ℝ) = _
  rw [Real.div_rpow rp.le pos.le]
  have h := Real.rpow_pos_of_pos pos (5/4:ℝ)
  field_simp


structure DiskInput (T : ℝ → Set Site) (C d : ℝ) : Prop where
  positive : 0 < d
  rim : ∀ᶠ R in atTop, diskExit (R+C) ⊆ T R ∧ T R ⊆ diskExit (R-C)
  asymptotic : Sharp (fun R => weight (T R)) d


end
end KiwiLean.R404.Triangular.Clock
namespace KiwiLean.R404.Triangular.PhysicalArm
open Set
structure DiskMasks (D : ℝ → Set Site) (B : ℝ) : Prop where
  error_nonneg : 0 ≤ B
  inner : ∀ u : ℝ, 1 ≤ u → ∀ x : Site, euclideanRadius x ≤ u-B → x ∈ D u
  outer : ∀ u : ℝ, 1 ≤ u → ∀ x ∈ D u, euclideanRadius x ≤ u+B


end KiwiLean.R404.Triangular.PhysicalArm

/-! Identifying DGLZ's one-central-hexagon, alternating, outer-*interior*
edge-contact paths with Kiwi's physical clock. The contact mask need not
contain the unbounded exterior. We sandwich at the level of events and
discard only a bounded microscopic change of the radius. -/
noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.PhysicalArm
open KiwiLean.R398.Arm

structure SingleHex (O:Set Site) (ω:Config) where
  direction:Fin 4→Fin 6
  ordered:StrictMono direction
  first:Bool
  endSite:Fin 4→Site
  contact:∀i,∃o∉O, adjacent (endSite i) o
  path:∀i,latticeWalkGraph.Walk (Clock.neighbor (direction i)) (endSite i)
  simple:∀i,(path i).IsPath
  disjoint:Pairwise (Disjoint on fun i=>{q:Site|q∈(path i).support})
  colored:∀i,∀q∈(path i).support,q∈O ∧ q≠0 ∧ ω q=Clock.parityColor first i

def alternatingFaces (O:Set Site) : Set Config := {ω|Nonempty (SingleHex O ω)}

private theorem loop_erase {V:Set Site} {x y:Site} (w:Walk V x y) :
    ∃p:latticeWalkGraph.Walk x y,p.IsPath ∧ ∀q∈p.support,q∈V := by
  obtain ⟨p,hp⟩ := LatticeWalkGraph.walk_with_support w
  exact ⟨p.bypass,p.bypass_isPath,fun z hz=>hp z (p.support_bypass_subset_support hz)⟩

private theorem walk_on_path {u v:Site} (p:latticeWalkGraph.Walk u v) :
    Walk {x:Site|x∈p.support} u v := by
  induction p with
  | nil => exact Walk.refl (by simp)
  | @cons a b c edge q ih =>
    have p₁:Walk {x:Site|x∈(SimpleGraph.Walk.cons edge q).support} a b :=
      (Walk.refl (by simp)).tail edge (by simp [q.start_mem_support])
    exact p₁.trans (ih.mono (by intro x h; exact List.mem_cons_of_mem _ h))

theorem far_to_single_hex {D:ℝ→Set Site} {B r:ℝ} (masks:DiskMasks D B)
    (r1:1≤r) (room:B+1≤r) :
    Clock.alternating (Clock.diskExit (r+B+1)) ⊆ alternatingFaces (D r) := by
  rintro ω ⟨A⟩
  have cut(i:Fin 4):∃t:Site,(∃o∉D r,adjacent t o) ∧ Walk (A.region i ∩ D r) (Clock.neighbor (A.direction i)) t := by
    obtain ⟨b,hb,path⟩:=A.reaches i
    have start:Clock.neighbor (A.direction i)∈D r:=masks.inner _ r1 _
      ((Clock.neighbor_near _).trans (by linarith only [room]))
    have finish:b∉D r := by
      intro q
      have := masks.outer _ r1 _ q
      change r+B+1≤euclideanRadius b at hb
      linarith
    rcases path.stay_or_first_exit start with inside|⟨t,o,w,edge,_,out⟩
    · exact (finish inside.target_mem.2).elim
    · exact ⟨t,⟨o,out,edge⟩,w⟩
  choose t outer walk using cut
  choose p simple support using fun i=>loop_erase (walk i)
  refine ⟨⟨A.direction,A.ordered,A.first,t,outer,p,simple,?_,?_⟩⟩
  · intro i k ne
    exact Set.disjoint_left.mpr fun q hi hk => Set.disjoint_left.mp (A.disjoint ne)
      (support i q hi).1 (support k q hk).1
  · intro i q h
    exact ⟨(support i q h).2,A.colored i q (support i q h).1⟩

theorem single_hex_to_near {D:ℝ→Set Site} {B r:ℝ} (masks:DiskMasks D B) (r1:1≤r) :
    alternatingFaces (D r) ⊆ Clock.alternating (Clock.diskExit (r-B-1)) := by
  rintro ω ⟨A⟩
  refine ⟨⟨A.direction,A.ordered,A.first,(fun i=>{q:Site|q∈(A.path i).support}),
    A.disjoint,(fun i q h=>(A.colored i q h).2),?_⟩⟩
  intro i
  obtain ⟨o,out,edge⟩:=A.contact i
  have lower:r-B<euclideanRadius o := lt_of_not_ge (fun low=>out (masks.inner _ r1 _ low))
  refine ⟨A.endSite i,?_,walk_on_path _⟩
  change r-B-1≤euclideanRadius (A.endSite i)
  linarith only [lower,adjacent_euclideanRadius_le edge]

theorem center_clock_of_single_hex {D:ℝ→Set Site} {B d:ℝ} (masks:DiskMasks D B)
    (law:Clock.Sharp (fun r=>(siteLaw critical).real (alternatingFaces (D r))) d) :
    Clock.Sharp (fun r=>Clock.weight (Clock.diskExit r)) d := by
  let c:=B+1
  have low:=law.shift c
  have high:=law.shift (-c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_ge_atTop (2*B+5)] with r h
    have r1:1≤r+c:=by dsimp only [c];linarith only [h,masks.error_nonneg]
    have sub:=single_hex_to_near masks r1
    rw [show r+c-B-1=r by dsimp [c];ring] at sub
    exact mul_le_mul_of_nonneg_right (measureReal_mono (μ:=siteLaw critical) sub (measure_ne_top _ _))
      (Real.rpow_nonneg (by linarith only [h,masks.error_nonneg]) _)
  · filter_upwards [eventually_ge_atTop (2*B+5)] with r h
    have r1:1≤r+(-c):=by dsimp only [c];linarith only [h,masks.error_nonneg]
    have room:B+1≤r+(-c):=by dsimp only [c];linarith only [h]
    have sub:=far_to_single_hex masks r1 room
    rw [show r+(-c)+B+1=r by dsimp [c];ring] at sub
    exact mul_le_mul_of_nonneg_right (measureReal_mono (μ:=siteLaw critical) sub (measure_ne_top _ _))
      (Real.rpow_nonneg (by linarith only [h,masks.error_nonneg]) _)

theorem disk_input_of_DGLZ {D:ℝ→Set Site} {B d:ℝ} (masks:DiskMasks D B) (dpos:0<d)
    (law:Clock.Sharp (fun r=>(siteLaw critical).real (alternatingFaces (D r))) d) :
    Clock.DiskInput Clock.diskExit 0 d := by
  refine ⟨dpos,Filter.Eventually.of_forall (fun r=>?_),center_clock_of_single_hex masks law⟩
  simp only [add_zero,sub_zero,Subset.rfl,and_self]

#print axioms far_to_single_hex
#print axioms single_hex_to_near
#print axioms center_clock_of_single_hex
#print axioms disk_input_of_DGLZ
end KiwiLean.R404.Triangular.PhysicalArm

```
