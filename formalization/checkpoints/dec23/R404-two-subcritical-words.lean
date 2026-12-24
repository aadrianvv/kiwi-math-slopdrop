import Mathlib.Data.Fin.Tuple.Sort
import KiwiLean.R404.TriangularReservoirScale
import KiwiLean.R398.ArmDomain
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic
import KiwiLean.R404.TriangularCylinderHarris
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import KiwiLean.R404.Dec23StripWindowCore
import KiwiLean.R398.HexSquareHalf
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.TriangularRectPivotalSum
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.TriangularHiddenMasks
section One
/-! Crop monochromatic paths to the actual edge boundaries of two nested sets of cells.
Endpoints are cells on the annulus side; every retained cell lies in the annulus.
This is a graph lemma, not an assumed percolation arm comparison. -/

noncomputable section
open Set Relation Function
open scoped Classical

namespace KiwiLean.R404.PolyClip

variable {α : Type*} (G : SimpleGraph α)

def Restricted (V : Set α) (x y : α) : Prop :=
  x ∈ V ∧ ReflTransGen (fun u v => G.Adj u v ∧ v ∈ V) x y

variable {G}

private theorem first_mem {V : Set α} {x y : α} (w : Restricted G V x y) : y ∈ V := by
  rcases w.2 with _ | ⟨_,e⟩
  · exact w.1
  · exact e.2

private theorem join {V : Set α} {x y z : α} (w : Restricted G V x y)
    (u : Restricted G V y z) : Restricted G V x z := ⟨w.1,w.2.trans u.2⟩

private theorem backwards {V : Set α} {x y : α} (w : Restricted G V x y) :
    Restricted G V y x := by
  obtain ⟨hx,h⟩ := w
  induction h with
  | refl => exact ⟨hx,.refl⟩
  | tail hprev he ih =>
    exact join ⟨he.2,ReflTransGen.single ⟨he.1.symm,first_mem (G:=G) ⟨hx,hprev⟩⟩⟩ ih

private theorem inside_or_exit {V D : Set α} {x y : α} (w : Restricted G V x y)
    (hx : x ∈ D) : Restricted G (V ∩ D) x y ∨
      ∃ u v, Restricted G (V ∩ D) x u ∧ G.Adj u v ∧ v ∈ V ∧ v ∉ D := by
  obtain ⟨hxV,h⟩ := w
  induction h with
  | refl => exact Or.inl ⟨⟨hxV,hx⟩,.refl⟩
  | @tail a b _ e ih =>
    rcases ih with hold | crossed
    · by_cases hb : b ∈ D
      · exact Or.inl ⟨hold.1,hold.2.tail ⟨e.1,e.2,hb⟩⟩
      · exact Or.inr ⟨a,b,hold,e.1,e.2,hb⟩
    · exact Or.inr crossed

private theorem retain_simple {V : Set α} {x y : α} (w : Restricted G V x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ V := by
  obtain ⟨hx,h⟩ := w
  have H : ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ V := by
    induction h with
    | refl => exact ⟨.nil,by simpa using hx⟩
    | @tail a b _ e ih =>
      obtain ⟨p,hp⟩ := ih
      refine ⟨p.concat e.1,fun v hv => ?_⟩
      rw [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hv
      exact hv.elim (hp v) (fun f => f.symm ▸ e.2)
  obtain ⟨p,hp⟩ := H
  exact ⟨p.bypass,p.bypass_isPath,fun z hz => hp z (p.support_bypass_subset_support hz)⟩

/-- An intrinsic, loop-erased path of cells in O minus I, starting at an
inner-side contact edge and ending at an outer-side contact edge. -/
def Crosses (I O V : Set α) : Prop :=
  ∃ x y, (∃ i ∈ I, G.Adj i x) ∧ (∃ o ∉ O, G.Adj y o) ∧
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.support, z ∈ V ∧ z ∈ O ∧ z ∉ I

/-- Last exit from I, first exit from O. No planarity, cyclic-order
postulate, arm separation or color switching enters this inclusion. -/
theorem crop {I O V : Set α} {a b : α} (near : a ∈ I) (far : b ∉ O)
    (nest : I ⊆ O) (gap : ∀ i ∈ I, ∀ v, G.Adj i v → v ∈ O)
    (path : Restricted G V a b) : Crosses (G:=G) I O V := by
  rcases inside_or_exit path (nest near) with h | ⟨u,v,w,uv,_,vout⟩
  · exact (far (first_mem h).2).elim
  · have uout : u ∉ I := fun h => vout (gap u h v uv)
    rcases inside_or_exit (backwards w) (show u ∈ Iᶜ from uout) with h | ⟨x,i,r,xi,_,outside⟩
    · exact ((first_mem h).2 near).elim
    · have ii : i ∈ I := by simpa using outside
      obtain ⟨p,hs,hp⟩ := retain_simple (backwards r)
      exact ⟨x,u,⟨i,ii,xi.symm⟩,⟨v,vout,uv⟩,p,hs,fun z hz =>
        ⟨(hp z hz).1.1,(hp z hz).1.2,(hp z hz).2⟩⟩

/-- The classical polychromatic event: j disjoint simple cell crossings,
and both colors occur. There is deliberately no cyclic order condition. -/
def Polychromatic (j : ℕ) (I O : Set α) (ω : α → Bool) : Prop :=
  ∃ (colors : Fin j → Bool) (V : Fin j → Set α),
    (∃ i,colors i = true) ∧ (∃ i,colors i = false) ∧ Pairwise (Disjoint on V) ∧
    ∀ i, Crosses (G:=G) I O (V i ∩ {z | ω z = colors i})

/-- The whole bundle is clipped simultaneously in its own pairwise disjoint
supports. The number of paths and their actual colors survive. -/
theorem bundle_crop {ι : Type*} {j : ℕ} (e : Fin j ≃ ι) {I O : Set α}
    {ω : α → Bool} (colors : ι → Bool) (V : ι → Set α) (a b : ι → α)
    (white : ∃ i, colors i = true) (black : ∃ i, colors i = false)
    (disj : Pairwise (Disjoint on V)) (colored : ∀ i,∀ z ∈ V i, ω z = colors i)
    (near : ∀ i, a i ∈ I) (far : ∀ i, b i ∉ O) (nest : I ⊆ O)
    (gap : ∀ i ∈ I, ∀ v, G.Adj i v → v ∈ O)
    (w : ∀ i, Restricted G (V i) (a i) (b i)) : Polychromatic (G:=G) j I O ω := by
  obtain ⟨i,hi⟩ := white
  obtain ⟨k,hk⟩ := black
  refine ⟨colors ∘ e,V ∘ e,⟨e.symm i,by simpa using hi⟩,
    ⟨e.symm k,by simpa using hk⟩,fun i k ne => disj (e.injective.ne ne),?_⟩
  intro l
  obtain ⟨x,y,hx,hy,p,hp,hz⟩ := crop (near (e l)) (far (e l)) nest gap (w (e l))
  exact ⟨x,y,hx,hy,p,hp,fun z h =>
    ⟨⟨(hz z h).1,colored (e l) z (hz z h).1⟩,(hz z h).2⟩⟩

#print axioms crop
#print axioms bundle_crop

end KiwiLean.R404.PolyClip
end
end One
section Two
/-! Scale bookkeeping for passing lattice boxes to the actual Euclidean
annuli of a bounded-error disk discretization. The small-ratio fallback
uses probability at most one, so no unseen uniformity at adjacent radii
is needed. -/
noncomputable section
namespace KiwiLean.R404.PolyClip

def padding (B : ℝ) : ℝ := 8*(B+1)

theorem padding_ge_eight {B:ℝ} (hB:0≤B) : 8≤padding B := by
  dsimp [padding]; linarith

structure SafeBand (B s t rin rout : ℝ) : Prop where
  enter : 1 ≤ rin
  leave : 1 ≤ rout
  ordered : rin < rout
  starts : 2*s ≤ rin-B
  step : rin+B+1 ≤ rout-B
  ends : rout+B < t/2

theorem safe_band {B s t : ℝ} (hB:0≤B) (hs:1≤s)
    (wide : 2*(padding B)^2*s ≤ t) :
    SafeBand B s t ((padding B)*s) (t/(padding B)) := by
  let k := padding B
  have k8 : 8≤k := padding_ge_eight hB
  have kp : 0<k := by linarith only [k8]
  have Bs : B ≤ B*s := le_mul_of_one_le_right hB hs
  have inner : 2*s + 2*B ≤ k*s := by
    dsimp [k,padding]
    nlinarith only [hs,hB,Bs]
  have doubled : 2*(k*s) ≤ t/k := by
    apply (le_div_iff₀ kp).2
    change 2*k^2*s ≤ t at wide
    nlinarith only [wide]
  have rout : 0<t/k := by linarith only [inner,doubled,hB,hs]
  have Bouter : B≤t/k := by linarith only [inner,doubled,hB,hs]
  have far : t/k+B<t/2 := by
    have e : (t/k)*k=t := div_mul_cancel₀ _ kp.ne'
    have hmul := mul_lt_mul_of_pos_right (show (4:ℝ)<k by linarith only [k8]) rout
    nlinarith only [e,hmul,Bouter]
  exact ⟨by linarith only [inner,hB,hs],by linarith only [inner,doubled,hB,hs],
    by linarith only [inner,doubled,hB,hs],by linarith only [inner,hB],
    by linarith only [inner,doubled,hs],far⟩

/-- Under the same bounded distortion used by the actual clipping, a
fixed-inner P4 upper yields exactly the required 5/4 power. -/
theorem four_cost {p L c k t : ℝ} (hk:0<k) (ht:0<t)
    (bound : p*(t/k)^(5/4:ℝ) ≤ L) (leq : c ≤ p) :
    c*t^(5/4:ℝ) ≤ L*k^(5/4:ℝ) := by
  have pwr := Real.rpow_pos_of_pos hk (5/4:ℝ)
  rw [Real.div_rpow ht.le hk.le] at bound
  calc c*t^(5/4:ℝ) ≤ p*t^(5/4:ℝ) := mul_le_mul_of_nonneg_right leq (by positivity)
       _ = (p*(t^(5/4:ℝ)/k^(5/4:ℝ)))*k^(5/4:ℝ) := by field_simp
       _ ≤ L*k^(5/4:ℝ) := mul_le_mul_of_nonneg_right bound pwr.le

/-- Both branches, including bounded aspect ratios, in one uniform six-arm estimate. -/
theorem six_cost {k q C s t P : ℝ} (hk:1≤k) (hq:0≤q)
    (hs:0<s) (ht:0<t) (prob:P≤1)
    (wide : 2*k^2*s≤t → P ≤ C * ((k*s)/(t/k))^q) :
    P ≤ (max 1 C)*(2*k^2)^q * (s/t)^q := by
  have kp : 0<k := zero_lt_one.trans_le hk
  have ratio : 0<s/t := div_pos hs ht
  have positive : 0 < (s/t)^q := Real.rpow_pos_of_pos ratio _
  by_cases h : 2*k^2*s≤t
  · have eq : k*s/(t/k) = k^2*(s/t) := by field_simp
    have c := wide h
    rw [eq,Real.mul_rpow (sq_nonneg _) ratio.le] at c
    have power : (k^2)^q ≤ (2*k^2)^q := Real.rpow_le_rpow (sq_nonneg _) (by nlinarith [sq_nonneg k]) hq
    calc P ≤ _ := c
         _ = (C*(k^2)^q)*(s/t)^q := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) power
           (Real.rpow_nonneg (sq_nonneg _) _) (le_trans zero_le_one (le_max_left _ _))) positive.le
  · have scale : 1 ≤ (2*k^2)*(s/t) := by
      rw [← mul_div_assoc,le_div_iff₀ ht,one_mul]; exact (lt_of_not_ge h).le
    have raised : 1 ≤ ((2*k^2)*(s/t))^q := Real.one_le_rpow scale hq
    rw [Real.mul_rpow (by positivity) ratio.le] at raised
    calc P ≤ 1 := prob
         _ ≤ _ := raised
         _ ≤ _ := by
           rw [mul_assoc]
           exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)

#print axioms safe_band
#print axioms four_cost
#print axioms six_cost
end KiwiLean.R404.PolyClip
end
end Two
noncomputable section
open Set Function
namespace KiwiLean.R404.Triangular
def AnnularShortcutSixArms (ω : Config) (c : Site) (r t : ℕ) : Prop :=
  Nonempty (ColorArmBundle (Fin 4 ⊕ Fin 2)
    (fun i => (SixArmColors ω i) ∩ {z | r ≤ latticeDist c z}) c r t)


end KiwiLean.R404.Triangular
end
/-! Translate literal integer-box arms to true Euclidean annuli in the
hexagonal-cell discretization of Du–Gao–Li–Zhuang, §2.2, (2.3). The
input specifying the discretized disks only traps their boundaries within
a bounded number of lattice spacings. In particular no cyclic reordering,
arm-separation estimate, power law, or comparison of probabilities is
used for the deterministic inclusion. -/
noncomputable section
open Set MeasureTheory Function
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.PhysicalArm
open KiwiLean.R404.PolyClip

/-- Bounded-error hexagonal discretizations. The elements of D u are
the actual hexagonal cells interior to the chosen u-rim. -/
structure DiskMasks (D : ℝ → Set Site) (B : ℝ) : Prop where
  error_nonneg : 0 ≤ B
  inner : ∀ u : ℝ, 1 ≤ u → ∀ x : Site, euclideanRadius x ≤ u-B → x ∈ D u
  outer : ∀ u : ℝ, 1 ≤ u → ∀ x ∈ D u, euclideanRadius x ≤ u+B

/-- A graph boundary edge is a common side of neighboring hexagons.
The graph crossing therefore carries the literal discrete start and end
contacts on the inside of the annulus. -/
def event (D : ℝ → Set Site) (j : ℕ) (u v : ℝ) : Set Config :=
  {ω | Polychromatic (G:=latticeWalkGraph) j (D u) (D v) ω}

theorem reads (D : ℝ → Set Site) (j : ℕ) (u v : ℝ) :
    ReadsColors (D v) (event D j u v) := by
  intro ω η same
  have move {ω η : Config} (same : EqOn ω η (D v)) (h : ω ∈ event D j u v) :
      η ∈ event D j u v := by
    obtain ⟨col,V,w,b,sep,arm⟩ := h
    refine ⟨col,V,w,b,sep,?_⟩
    intro i
    obtain ⟨x,y,hx,hy,p,hp,supp⟩ := arm i
    refine ⟨x,y,hx,hy,p,hp,?_⟩
    intro z hz
    obtain ⟨⟨hc,cc⟩,zo,zi⟩ := supp z hz
    exact ⟨⟨hc,(same zo).symm.trans cc⟩,zo,zi⟩
  exact ⟨move same,move same.symm⟩

theorem measurable {D : ℝ → Set Site} {B : ℝ} (disks : DiskMasks D B)
    (j : ℕ) (u v : ℝ) (hv : 1≤v) : MeasurableSet (event D j u v) := by
  exact (reads D j u v).measurableSet <| (finite_euclideanDisk (v+B+1)).subset
    (fun x hx => (disks.outer v hv x hx).trans_lt (by linarith))

/-- The box center may be arbitrary; centering is performed on both
the paths and the actual configuration. -/
theorem crop_box {D : ℝ → Set Site} {B : ℝ} (disks : DiskMasks D B)
    {ω : Config} {z : Site} {s t : ℕ} {ι : Type*} {j : ℕ} (e : Fin j ≃ ι)
    (C : ι → Set Site) (W : ColorArmBundle ι C z s t) (clr : ι → Bool)
    (white : ∃ i,clr i=true) (black : ∃ i,clr i=false)
    (color : ∀ i, ∀ x ∈ C i, ω x=clr i) (hs : 1≤s)
    (wide : 2*(padding B)^2*(s:ℝ) ≤ (t:ℝ)) :
    shiftConfig z ω ∈ event D j (padding B*(s:ℝ)) ((t:ℝ)/padding B) := by
  let k := padding B
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have guard := safe_band disks.error_nonneg hs' wide
  let V := fun i => {x : Site | z+x ∈ W.region i}
  let a := fun i => -z + W.source i
  let b := fun i => -z + W.target i
  have move (v : Site) : siteRadius (-z+v) = latticeDist z v := by
    simp only [latticeDist,sub_eq_add_neg,add_comm (-z) v]
  have wn (i : ι) : Walk (V i) (a i) (b i) := by
    apply (W.walk i).add_left (-z)
    intro x hx
    change z+(-z+x) ∈ W.region i
    simpa only [add_neg_cancel_left] using hx
  have source (i : ι) : a i ∈ D (k*(s:ℝ)) := by
    apply disks.inner _ guard.enter
    apply le_trans (euclideanRadius_le_two_siteRadius _)
    apply le_trans _ guard.starts
    have le : siteRadius (a i) ≤ s := (move (W.source i)).trans_le (W.starts i)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num)
  have last (i : ι) : b i ∉ D ((t:ℝ)/k) := by
    intro inside
    have up := disks.outer _ guard.leave _ inside
    have low := latticeRadius_le_twice_euclidean (b i)
    have ht : siteRadius (b i) = t := (move (W.target i)).trans (W.ends i)
    rw [ht] at low
    linarith only [up,low,guard.ends]
  have nest : D (k*(s:ℝ)) ⊆ D ((t:ℝ)/k) := by
    intro x hx
    apply disks.inner _ guard.leave
    linarith only [disks.outer _ guard.enter x hx,guard.step]
  have gap (x : Site) (hx : x ∈ D (k*(s:ℝ))) (y : Site) (edge : adjacent x y) :
      y ∈ D ((t:ℝ)/k) := by
    apply disks.inner _ guard.leave
    linarith only [disks.outer _ guard.enter x hx,adjacent_euclideanRadius_le edge,guard.step]
  exact bundle_crop (G:=latticeWalkGraph) e clr V a b white black
    (fun i j ne => Set.disjoint_left.mpr fun _ h h' =>
      Set.disjoint_left.mp (W.disjoint ne) h h')
    (fun i x hx => color i (z+x) (W.colored i hx).1) source last nest gap wn

theorem four_box_subset {D : ℝ → Set Site} {B : ℝ} (disks : DiskMasks D B)
    (z : Site) {t : ℕ} (wide : 2*(padding B)^2 ≤ (t:ℝ)) :
    {ω | Pivotal.FourBox ω z t} ⊆ shiftConfig z ⁻¹' event D 4 (padding B) ((t:ℝ)/padding B) := by
  rintro ω ⟨W⟩
  let col : Fin 2 ⊕ Fin 2 → Bool := Sum.elim (fun _=>true) (fun _=>false)
  have h := crop_box disks (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm
    (Pivotal.pivotalColors ω) W col ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) x hx <;> exact hx) (by decide)
    (by simpa only [Nat.cast_one,mul_one] using wide)
  change shiftConfig z ω ∈ event D 4 (padding B) ((t:ℝ)/padding B)
  change shiftConfig z ω ∈ event D 4 (padding B*((1:ℕ):ℝ)) ((t:ℝ)/padding B) at h
  simpa only [Nat.cast_one,mul_one] using h

theorem six_box_subset {D : ℝ → Set Site} {B : ℝ} (disks : DiskMasks D B)
    (z : Site) {s t : ℕ} (hs : 1≤s) (wide : 2*(padding B)^2*(s:ℝ) ≤ (t:ℝ)) :
    {ω | AnnularShortcutSixArms ω z s t} ⊆
      shiftConfig z ⁻¹' event D 6 (padding B*(s:ℝ)) ((t:ℝ)/padding B) := by
  rintro ω ⟨W⟩
  let col : Fin 4 ⊕ Fin 2 → Bool := Sum.elim (fun _=>true) (fun _=>false)
  exact crop_box disks (finSumFinEquiv : Fin 4 ⊕ Fin 2 ≃ Fin 6).symm
    (fun i => (SixArmColors ω i) ∩ {v | s≤latticeDist z v}) W
    col ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩ (by rintro (i|i) x hx <;> exact hx.1) hs wide

/-- The estimate uses the original invariant Bernoulli measure and the
origin-centered published event, not an assumed translated comparison. -/
theorem prob_preimage (p : Icc (0:ℝ) 1) (z : Site) {A : Set Config} (ha : MeasurableSet A) :
    (siteLaw p).real (shiftConfig z ⁻¹' A) = (siteLaw p).real A := by
  rw [← map_measureReal_apply (measurePreserving_shiftConfig p z).measurable ha,
    (measurePreserving_shiftConfig p z).map_eq]

theorem four_prob {D : ℝ → Set Site} {B : ℝ} (disks : DiskMasks D B)
    (p : Icc (0:ℝ) 1) (z : Site) {t : ℕ} (wide : 2*(padding B)^2≤(t:ℝ)) :
    (siteLaw p).real {ω | Pivotal.FourBox ω z t} ≤ (siteLaw p).real (event D 4 (padding B) ((t:ℝ)/padding B)) := by
  have safe := safe_band (s:=1) disks.error_nonneg le_rfl (by simpa using wide)
  exact (measureReal_mono (four_box_subset disks z wide) (measure_ne_top _ _)).trans_eq
    (prob_preimage p z (measurable disks 4 _ _ safe.leave))

theorem six_prob {D : ℝ → Set Site} {B : ℝ} (disks : DiskMasks D B)
    (p : Icc (0:ℝ) 1) (z : Site) {s t : ℕ} (hs : 1≤s)
    (wide : 2*(padding B)^2*(s:ℝ) ≤ (t:ℝ)) :
    (siteLaw p).real {ω | AnnularShortcutSixArms ω z s t} ≤
      (siteLaw p).real (event D 6 (padding B*(s:ℝ)) ((t:ℝ)/padding B)) := by
  have safe := safe_band disks.error_nonneg (by exact_mod_cast hs : (1:ℝ)≤s) wide
  exact (measureReal_mono (six_box_subset disks z hs wide) (measure_ne_top _ _)).trans_eq
    (prob_preimage p z (measurable disks 6 _ _ safe.leave))

#print axioms crop_box
#print axioms four_prob
#print axioms six_prob
end KiwiLean.R404.Triangular.PhysicalArm
end
/-! No caller-supplied comparison of arbitrary order to alternating
arms is required here. Inputs are the critical physical polychromatic
P4/P6 estimates (Du–Gao–Li–Zhuang, (1.6) and Remark 2.7), and a
near-critical physical annulus comparison below a small fraction of
correlation length (Nolin). They are explicit priors, not imported
kernel proofs of those papers. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.PhysicalArm
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

def weight (D : ℝ → Set Site) (p : Icc (0:ℝ) 1) (j : ℕ) (u v : ℝ) :=
  (siteLaw p).real (event D j u v)

/-- Exact critical estimates; four arms only with one fixed inner
radius, six arms with the inner radius allowed to vary. -/
structure CriticalPowers (D : ℝ → Set Site) (B C₄ C₆ β : ℝ) : Prop where
  beta_pos : 0 < β
  four : ∀ v, padding B < v → weight D critical 4 (padding B) v*v^(5/4:ℝ) ≤ C₄
  six : ∀ u v : ℝ, 1 ≤ u → u < v →
    weight D critical 6 u v ≤ C₆*(u/v)^(2+β)

/-- Nearcritical comparison is applied to the same *physical*
polychromatic events at both parameters, never to the target box events. -/
structure SmallMeshComparison (D : ℝ → Set Site) (e A : ℝ) : Prop where
  width : 0 < e
  cost : 0 ≤ A
  compare : ∀ j : ℕ, (j=4 ∨ j=6) → ∀ u v : ℝ, 1≤u → u<v →
    ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)| *v^(3/4:ℝ)≤e →
    weight D p j u v ≤ A * weight D critical j u v

private theorem smaller_window {k t e m : ℝ} (hk : 1≤k) (ht : 0≤t)
    (hm:0≤m) (small:m*t^(3/4:ℝ)≤e) : m*(t/k)^(3/4:ℝ)≤e := by
  have kp := zero_lt_one.trans_le hk
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ht kp.le)
    (div_le_self ht hk) (by norm_num)) hm).trans small

theorem four_window {D : ℝ → Set Site} {B C₄ C₆ β e A : ℝ} (disks : DiskMasks D B)
    (crit : CriticalPowers D B C₄ C₆ β) (mesh : SmallMeshComparison D e A) :
    ∃ K≥1, ∀ t : ℕ, 1≤t → ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|Pivotal.FourBox ω 0 t} ≤ K*(t:ℝ)^(-(5/4:ℝ)) := by
  let k := padding B
  have k1 : 1≤k := (by norm_num : (1:ℝ)≤8).trans (padding_ge_eight disks.error_nonneg)
  have kp := zero_lt_one.trans_le k1
  let K := max 1 (max ((A*C₄)*k^(5/4:ℝ)) ((2*k^2)^(5/4:ℝ)))
  refine ⟨K,le_max_left _ _,?_⟩
  intro t ht p near
  have tp : 0<(t:ℝ) := by exact_mod_cast zero_lt_one.trans_le ht
  rw [Real.rpow_neg tp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos tp _)]
  by_cases wide : 2*k^2≤(t:ℝ)
  · have guard := safe_band (s:=1) disks.error_nonneg le_rfl (by simpa using wide)
    have sep : k<(t:ℝ)/k := by simpa only [mul_one] using guard.ordered
    have comp := mesh.compare 4 (Or.inl rfl) k ((t:ℝ)/k) k1 sep p
      (smaller_window k1 tp.le (abs_nonneg _) near)
    have central := crit.four ((t:ℝ)/k) sep
    have bound : weight D p 4 k ((t:ℝ)/k)*((t:ℝ)/k)^(5/4:ℝ) ≤ A*C₄ :=
      (mul_le_mul_of_nonneg_right comp (Real.rpow_nonneg (div_nonneg tp.le kp.le) _)).trans
        ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left central mesh.cost))
    exact (four_cost kp tp bound (four_prob disks p 0 wide)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have prob : (siteLaw p).real {ω|Pivotal.FourBox ω 0 t}≤1 := measureReal_le_one
    exact (mul_le_of_le_one_left (Real.rpow_nonneg tp.le _) prob).trans
      ((Real.rpow_le_rpow tp.le (lt_of_not_ge wide).le (by norm_num)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

theorem six_window {D : ℝ → Set Site} {B C₄ C₆ β e A : ℝ} (disks : DiskMasks D B)
    (crit : CriticalPowers D B C₄ C₆ β) (mesh : SmallMeshComparison D e A) :
    ∃ K≥0, ∀ (z : Site) (s t : ℕ), 0<s → s<t → ∀ p : Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t} ≤ K*((s:ℝ)/(t:ℝ))^(2+β) := by
  let k := padding B
  have k1 : 1≤k := (by norm_num : (1:ℝ)≤8).trans (padding_ge_eight disks.error_nonneg)
  have kp := zero_lt_one.trans_le k1
  have ex : 0≤2+β := by linarith only [crit.beta_pos]
  refine ⟨max 1 (A*C₆)*(2*k^2)^(2+β),by positivity,?_⟩
  intro z s t sp st p near
  have sp' : 0<(s:ℝ) := by exact_mod_cast sp
  have tp : 0<(t:ℝ) := by exact_mod_cast sp.trans st
  apply six_cost k1 ex sp' tp measureReal_le_one
  intro wide
  have guard := safe_band disks.error_nonneg (by exact_mod_cast sp : (1:ℝ)≤s) wide
  have comp := mesh.compare 6 (Or.inr rfl) (k*(s:ℝ)) ((t:ℝ)/k) guard.enter guard.ordered p
    (smaller_window k1 tp.le (abs_nonneg _) near)
  have c := crit.six _ _ guard.enter guard.ordered
  exact (six_prob disks p z sp wide).trans (comp.trans
    ((mul_le_mul_of_nonneg_left c mesh.cost).trans_eq (mul_assoc _ _ _).symm))

private theorem choose_fraction {e Λ : ℝ} (ep : 0<e) (Λn : 0≤Λ) :
    ∃ d : ℝ, 0<d ∧ d≤1 ∧ Λ*d^(3/4:ℝ)≤e := by
  have lp : 0<Λ+1 := by linarith
  have yp : 0<e/(Λ+1) := div_pos ep lp
  let d := min 1 ((e/(Λ+1))^(4/3:ℝ))
  have p := Real.rpow_pos_of_pos yp (4/3:ℝ)
  have dp : 0<d := lt_min zero_lt_one p
  refine ⟨d,dp,min_le_left _ _,?_⟩
  have bound : d^(3/4:ℝ) ≤ e/(Λ+1) := by
    calc _ ≤ ((e/(Λ+1))^(4/3:ℝ))^(3/4:ℝ) :=
             Real.rpow_le_rpow dp.le (min_le_right _ _) (by norm_num)
         _ = _ := by rw [← Real.rpow_mul yp.le]; norm_num
  have f : (Λ+1)*(e/(Λ+1))=e := by field_simp
  exact (mul_le_mul_of_nonneg_left bound Λn).trans ((mul_le_mul_of_nonneg_right
    (by linarith : Λ≤Λ+1) yp.le).trans_eq f)

theorem local_six {D : ℝ → Set Site} {B C₄ C₆ β e A : ℝ} (disks : DiskMasks D B)
    (crit : CriticalPowers D B C₄ C₆ β) (mesh : SmallMeshComparison D e A) :
    ∀ Λ : ℝ, 0≤Λ → ∃ d C β' : ℝ, 0<d ∧ d≤1 ∧ 0≤C ∧ 0<β' ∧ ∀ᶠ R : ℝ in atTop,
      ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
      ∀ (z : Site) (s t : ℕ), 0<s → s<t → (t:ℝ)≤d*R →
        (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤C*((s:ℝ)/(t:ℝ))^(2+β') := by
  obtain ⟨C,c0,S⟩ := six_window disks crit mesh
  intro Λ Λ0
  obtain ⟨d,dp,d1,de⟩ := choose_fraction mesh.width Λ0
  refine ⟨d,C,β,dp,d1,c0,crit.beta_pos,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  intro p near z s t sp st ht
  apply S z s t sp st p
  have re := Real.rpow_pos_of_pos rp (3/4:ℝ)
  calc |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)
      ≤ (Λ*R^(-(3/4:ℝ)))*(d*R)^(3/4:ℝ) := mul_le_mul near
         (Real.rpow_le_rpow (Nat.cast_nonneg _) ht (by norm_num))
         (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ = Λ*d^(3/4:ℝ) := by
      rw [Real.rpow_neg rp.le,Real.mul_rpow dp.le rp.le]; field_simp
    _ ≤ e := de

#print axioms four_window
#print axioms six_window
#print axioms local_six
end KiwiLean.R404.Triangular.PhysicalArm

end
/-! Nolin §2: actual two-rhombus annuli in the triangular-lattice basis.
Words are read counterclockwise, up to cyclic rotation. -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip

/-- Bottom, right, top, left around the literal inner rhombus. Corners
have one value, and no tie can occur for different contacts. -/
def rimKey (r:ℕ) (x:Site) : ℤ :=
  if x.2= -(r:ℤ) then x.1+r else if x.1=r then 3*(r:ℤ)+x.2
  else if x.2=r then 5*(r:ℤ)-x.1 else 7*(r:ℤ)-x.2

private theorem rim_coordinate {x y:ℤ} {r:ℕ} (h:max x.natAbs y.natAbs=r) :
    -(r:ℤ)≤x ∧ x≤r ∧ -(r:ℤ)≤y ∧ y≤r ∧ (x= -(r:ℤ) ∨ x=r ∨ y= -(r:ℤ) ∨ y=r) := by
  omega

theorem rimKey_inj (r:ℕ) : InjOn (rimKey r) {x:Site|siteRadius x=r} := by
  rintro ⟨x,y⟩ h₁ ⟨u,v⟩ h₂ h
  have H:=rim_coordinate (show max x.natAbs y.natAbs=r from h₁)
  have J:=rim_coordinate (show max u.natAbs v.natAbs=r from h₂)
  dsimp only [rimKey] at h
  apply Prod.ext <;> dsimp only
  all_goals split_ifs at h <;> omega

abbrev MixedWord (j:ℕ) := {w:Fin j→Bool // (∃i,w i=true) ∧ (∃i,w i=false)}

structure Witness {j:ℕ} (w:MixedWord j) (s t:ℕ) (ω:Config) where
  rot : Equiv.Perm (Fin j)
  cyclic : ∃k:ℕ,∀i:Fin j,(rot i).val=(i.val+k)%j
  V : Fin j→Set Site
  x : Fin j→Site
  y : Fin j→Site
  separate : Pairwise (Disjoint on V)
  inner : ∀i,siteRadius (x i)=s
  outer : ∀i,siteRadius (y i)=t
  order : StrictMono (fun i=>rimKey s (x i))
  subset : ∀i,∀q∈V i,s≤siteRadius q ∧ siteRadius q≤t ∧ ω q=w.val (rot i)
  walk : ∀i,Walk (V i) (x i) (y i)

def event {j:ℕ} (w:MixedWord j) (s t:ℕ) : Set Config := {ω|Nonempty (Witness w s t ω)}

theorem measurable {j:ℕ} (w:MixedWord j) (s t:ℕ) : MeasurableSet (event w s t) := by
  apply ReadsColors.measurableSet (S:=boxAround 0 t) _ (finite_boxAround 0 t)
  intro ω ν eq
  have changeColors {ω ν:Config} (same:EqOn ω ν (boxAround 0 t)) (H:ω∈event w s t) : ν∈event w s t := by
    obtain ⟨a⟩:=H
    refine ⟨{ a with subset := ?_ }⟩
    intro i q hq
    obtain ⟨ha,hb,hc⟩:=a.subset i q hq
    have mem:q∈boxAround 0 t := by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using hb
    exact ⟨ha,hb,(same mem).symm.trans hc⟩
  exact ⟨changeColors eq,changeColors eq.symm⟩

private theorem trim {U:Set Site} {z a b:Site} {s:ℕ} (w:Walk U a b)
    (start:a∈boxAround z s) (last:s<latticeDist z b) :
    ∃x,latticeDist z x=s ∧ Walk (U ∩ {v|s≤latticeDist z v}) x b := by
  let D:={v | s<latticeDist z v}
  rcases w.symm.stay_or_first_exit (D:=D) last with stay|⟨u,v,cut,edge,hv,out⟩
  · exact ((not_lt_of_ge (show latticeDist z a≤s from start)) (show s<latticeDist z a from stay.target_mem.2)).elim
  · have hu:s<latticeDist z u:=cut.target_mem.2
    have hv':latticeDist z v≤s:=le_of_not_gt out
    have step := (latticeDist_triangle z v u).trans (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
    have eq:latticeDist z v=s := by omega
    have pre : Walk (U ∩ {v|s≤latticeDist z v}) b u :=
      cut.mono (inter_subset_inter Subset.rfl (fun _ hz=>(show s<latticeDist z _ from hz).le))
    exact ⟨v,eq,(pre.tail edge ⟨hv,eq.ge⟩).symm⟩

theorem word_of_bundle {j:ℕ} {ι:Type*} (e:Fin j≃ι) {ω:Config} {z:Site} {s t:ℕ}
    (lt:s<t) (C:ι→Set Site) (W:ColorArmBundle ι C z s t)
    (col:ι→Bool) (white:∃i,col i=true) (black:∃i,col i=false)
    (color:∀i,∀v∈C i, ω v=col i) :
    ∃w:MixedWord j, shiftConfig z ω ∈ event w s t := by
  have clips(i:Fin j):∃x,latticeDist z x=s ∧
      Walk (W.region (e i) ∩ {v|s≤latticeDist z v}) x (W.target (e i)) :=
    trim (W.walk _) (W.starts _) (by rw [W.ends]; exact lt)
  choose x radius path using clips
  let near (i:Fin j):=-z+x i
  have eq(v:Site):siteRadius (-z+v)=latticeDist z v := by
    simp only [latticeDist,sub_eq_add_neg,add_comm (-z) v]
  have source(i:Fin j):siteRadius (near i)=s := (eq _).trans (radius i)
  have inj:Injective near := by
    intro i k same
    have xeq:x i=x k := add_left_cancel same
    by_contra hi
    have ii := (path i).1.1
    have kk := (path k).1.1
    exact Set.disjoint_left.mp (W.disjoint (e.injective.ne hi)) ii (xeq.symm ▸ kk)
  let f(i:Fin j):=rimKey s (near i)
  have fi:Injective f:=fun i k h=>inj (rimKey_inj s (source i) (source k) h)
  let a:=Tuple.sort f
  let w:Fin j→Bool:=fun i=>col (e (a i))
  have mixed (b:Bool) (wb:∃i,col i=b) : ∃i,w i=b := by
    obtain ⟨i,hi⟩:=wb
    exact ⟨a.symm (e.symm i),by simpa only [w,Equiv.apply_symm_apply] using hi⟩
  refine ⟨⟨w,mixed true white,mixed false black⟩,⟨{
    rot:=Equiv.refl _
    cyclic:=⟨0,fun i=>by simp only [Equiv.refl_apply,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]⟩
    V:=fun i=>{q | z+q ∈ W.region (e (a i)) ∩ {v|s≤latticeDist z v}}
    x:=fun i=>near (a i)
    y:=fun i=>-z+W.target (e (a i))
    separate:=?_
    inner:=fun i=>source (a i)
    outer:=fun i=>(eq _).trans (W.ends _)
    order:=(Tuple.monotone_sort f).strictMono_of_injective (fi.comp a.injective)
    subset:=?_
    walk:=?_ }⟩⟩
  · intro i k ne
    exact Set.disjoint_left.mpr fun _ h h'=> Set.disjoint_left.mp (W.disjoint (e.injective.ne (a.injective.ne ne))) h.1 h'.1
  · intro i q hq
    have ht:=W.colored (e (a i)) hq.1
    have rad:latticeDist z (z+q)=siteRadius q := by simp [latticeDist]
    exact ⟨rad ▸ hq.2,rad ▸ (show latticeDist z (z+q)≤t from ht.2),color _ _ ht.1⟩
  · intro i
    apply (path (a i)).add_left (-z)
    intro q hq
    change z+(-z+q) ∈ W.region (e (a i)) ∩ {v|s≤latticeDist z v}
    simpa only [add_neg_cancel_left] using hq

theorem critical_word_subset {D:ℝ→Set Site} {B:ℝ} (disks:PhysicalArm.DiskMasks D B)
    {j s t:ℕ} (w:MixedWord j) (hs:1≤s)
    (wide:2*(padding B)^2*(s:ℝ)≤(t:ℝ)) :
    event w s t ⊆ PhysicalArm.event D j (padding B*(s:ℝ)) ((t:ℝ)/padding B) := by
  rintro ω ⟨H⟩
  let col (i:Fin j):=w.val (H.rot i)
  let C (i:Fin j):={q:Site|ω q=col i}
  let W:ColorArmBundle (Fin j) C 0 s t := {
    region:=H.V,source:=H.x,target:=H.y,disjoint:=H.separate,
    colored:=fun i q h=>⟨(H.subset i q h).2.2,by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using (H.subset i q h).2.1⟩,
    starts:=fun i=>by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using (H.inner i).le,
    ends:=fun i=>by simpa only [latticeDist,sub_zero] using H.outer i,
    walk:=H.walk}
  obtain ⟨i,wi⟩:=w.property.1
  obtain ⟨k,wk⟩:=w.property.2
  have Q:=PhysicalArm.crop_box disks (Equiv.refl _) C W col
    ⟨H.rot.symm i,by simpa only [col,Equiv.apply_symm_apply] using wi⟩
    ⟨H.rot.symm k,by simpa only [col,Equiv.apply_symm_apply] using wk⟩
    (fun _ _ h=>h) hs wide
  have same:shiftConfig (0:Site) ω=ω:=by funext x; simp only [shiftConfig,zero_add]
  rwa [same] at Q

#print axioms rimKey_inj
#print axioms word_of_bundle
#print axioms critical_word_subset
end KiwiLean.R404.Triangular.Nolin
end
/-! Nolin §4.1 allows both extremities to be uncolored. We record
counterclockwise order where the actual first edges meet the half-integer
rhombus, so even coincident boundary vertices are not conflated. The
subsequent DGLZ comparison uses only the strict interior of the annulus. -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip

private theorem coordinate_step {ax ay bx by':ℤ} (e:adjacent (ax,ay) (bx,by')) :
    (bx=ax+1 ∧ by'=ay) ∨ (bx=ax-1 ∧ by'=ay) ∨
    (bx=ax ∧ by'=ay+1) ∨ (bx=ax ∧ by'=ay-1) ∨
    (bx=ax+1 ∧ by'=ay-1) ∨ (bx=ax-1 ∧ by'=ay+1) := by
  have one {v:ℤ} (h:|v|=1):v=1 ∨ v= -1 := abs_eq_abs.mp (h.trans (by decide : (1:ℤ)=|1|))
  change (|bx-ax|=1 ∧ by'=ay) ∨ (bx=ax ∧ |by'-ay|=1) ∨ (bx+by'=ax+ay ∧ |bx-ax|=1) at e
  rcases e with ⟨h,h'⟩|⟨h',h⟩|⟨h',h⟩
  all_goals rcases one h with hh|hh <;> omega

theorem midpoint_layer {a b:Site} {s:ℕ} (ha:siteRadius a=s) (hb:siteRadius b=s+1)
    (edge:adjacent a b) : siteRadius (a+b)=2*s+1 := by
  rcases a with ⟨ax,ay⟩; rcases b with ⟨bx,by'⟩
  change max ax.natAbs ay.natAbs=s at ha
  change max bx.natAbs by'.natAbs=s+1 at hb
  change max (ax+bx).natAbs (ay+by').natAbs=2*s+1
  have step:=coordinate_step edge
  have A: -(s:ℤ)≤ax ∧ ax≤s ∧ -(s:ℤ)≤ay ∧ ay≤s := by omega
  have F:bx= -(s:ℤ)-1 ∨ bx=(s:ℤ)+1 ∨ by'= -(s:ℤ)-1 ∨ by'=(s:ℤ)+1 := by omega
  omega

/-- Two embedded lattice edges do not have a common midpoint unless
they are the same edge up to reversal. The parity constraints are exact. -/
theorem midpoint_determines_edge {a b c d:Site} (ab:adjacent a b) (cd:adjacent c d)
    (h:a+b=c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases a with ⟨ax,ay⟩;rcases b with ⟨bx,by'⟩;rcases c with ⟨cx,cy⟩;rcases d with ⟨dx,dy⟩
  have p := congrArg Prod.fst h
  have q := congrArg Prod.snd h
  change ax+bx=cx+dx at p
  change ay+by'=cy+dy at q
  simp only [Prod.mk.injEq]
  have st:=coordinate_step ab
  have st':=coordinate_step cd
  omega

structure RelaxedWitness {j:ℕ} (w:MixedWord j) (s t:ℕ) (ω:Config) where
  rot : Equiv.Perm (Fin j)
  cyclic : ∃k:ℕ,∀i:Fin j,(rot i).val=(i.val+k)%j
  a : Fin j→Site
  x : Fin j→Site
  y : Fin j→Site
  b : Fin j→Site
  first : ∀i,siteRadius (a i)=s ∧ adjacent (a i) (x i) ∧ siteRadius (x i)=s+1
  last : ∀i,siteRadius (b i)=t ∧ adjacent (y i) (b i) ∧ siteRadius (y i)+1=t
  order : StrictMono (fun i=>rimKey (2*s+1) (a i+x i))
  path : ∀i,latticeWalkGraph.Walk (x i) (y i)
  simple : ∀i,(path i).IsPath
  disjoint : Pairwise (Disjoint on fun i=>{q:Site|q∈(path i).support})
  colored : ∀i,∀q∈(path i).support,s<siteRadius q ∧ siteRadius q<t ∧ ω q=w.val (rot i)

def relaxedEvent {j:ℕ} (w:MixedWord j) (s t:ℕ) : Set Config := {ω|Nonempty (RelaxedWitness w s t ω)}

theorem relaxed_measurable {j:ℕ} (w:MixedWord j) (s t:ℕ) : MeasurableSet (relaxedEvent w s t) := by
  apply ReadsColors.measurableSet (S:=boxAround 0 t) _ (finite_boxAround 0 t)
  intro ω ν eq
  have changeColors {ω ν:Config} (same:EqOn ω ν (boxAround 0 t)) (H:ω∈relaxedEvent w s t) : ν∈relaxedEvent w s t := by
    obtain ⟨a⟩:=H
    refine ⟨{ a with colored := ?_ }⟩
    intro i q hq
    obtain ⟨ha,hb,hc⟩:=a.colored i q hq
    have mem:q∈boxAround 0 t := by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using hb.le
    exact ⟨ha,hb,(same mem).symm.trans hc⟩
  exact ⟨changeColors eq,changeColors eq.symm⟩

theorem relaxed_of_bundle {j:ℕ} {ι:Type*} (e:Fin j≃ι) {ω:Config} {z:Site} {s t:ℕ}
    (lt:s+1<t) (C:ι→Set Site) (W:ColorArmBundle ι C z s t)
    (col:ι→Bool) (white:∃i,col i=true) (black:∃i,col i=false)
    (color:∀i,∀v∈C i, ω v=col i) :
    ∃w:MixedWord j, shiftConfig z ω ∈ relaxedEvent w s t := by
  let I:={q:Site|siteRadius q≤s}
  let O:={q:Site|siteRadius q<t}
  let V (i:Fin j):={q:Site|z+q∈W.region (e i)}
  have eq(v:Site):siteRadius (-z+v)=latticeDist z v := by simp only [latticeDist,sub_eq_add_neg,add_comm (-z) v]
  have clip (i:Fin j):Crosses (G:=latticeWalkGraph) I O (V i) := by
    apply crop (a:=-z+W.source (e i)) (b:=-z+W.target (e i))
    · exact (eq _).trans_le (W.starts _)
    · change ¬siteRadius (-z+W.target (e i))<t
      rw [eq,W.ends];omega
    · exact fun _ h=>(show siteRadius _≤s from h).trans_lt (by omega)
    · intro a ha b edge
      change siteRadius b<t
      have := adjacent_siteRadius_le edge
      change siteRadius a≤s at ha
      omega
    · apply (W.walk (e i)).add_left (-z)
      intro q hq
      change z+(-z+q) ∈ W.region (e i)
      simpa only [add_neg_cancel_left] using hq
  choose x y inn out P simpP good using clip
  choose a aI ax using inn
  choose b bO yb using out
  have boundaries (i:Fin j) :
      (siteRadius (a i)=s ∧ adjacent (a i) (x i) ∧ siteRadius (x i)=s+1) ∧
      siteRadius (b i)=t ∧ adjacent (y i) (b i) ∧ siteRadius (y i)+1=t := by
    have hi:=good i (x i) (P i).start_mem_support
    have ho:=good i (y i) (P i).end_mem_support
    have al:siteRadius (a i)≤s := aI i
    have ol:¬siteRadius (b i)<t := bO i
    have xl:¬siteRadius (x i)≤s := hi.2.2
    have yl:siteRadius (y i)<t := ho.2.1
    have ei:=adjacent_siteRadius_le (ax i)
    have eo:=adjacent_siteRadius_le (yb i)
    exact ⟨⟨by omega,ax i,by omega⟩,by omega,yb i,by omega⟩
  let key(i:Fin j):=rimKey (2*s+1) (a i+x i)
  have mm(i:Fin j):siteRadius (a i+x i)=2*s+1 :=
    midpoint_layer (boundaries i).1.1 (boundaries i).1.2.2 (ax i)
  have ki : Injective key := by
    intro i k same
    have mids := rimKey_inj (2*s+1) (mm i) (mm k) same
    rcases midpoint_determines_edge (ax i) (ax k) mids with ⟨_,xx⟩|⟨bad,_⟩
    · by_contra ne
      have iS := (good i (x i) (P i).start_mem_support).1
      have kS := (good k (x k) (P k).start_mem_support).1
      exact Set.disjoint_left.mp (W.disjoint (e.injective.ne ne)) iS (xx.symm ▸ kS)
    · have h:siteRadius (a i)=siteRadius (x k):=congrArg siteRadius bad
      rw [(boundaries i).1.1,(boundaries k).1.2.2] at h;omega
  let orderPerm:=Tuple.sort key
  let w:Fin j→Bool:=fun i=>col (e (orderPerm i))
  have mixed (v:Bool) (h:∃i,col i=v):∃i,w i=v := by
    obtain ⟨i,hi⟩:=h
    exact ⟨orderPerm.symm (e.symm i),by simpa only [w,Equiv.apply_symm_apply] using hi⟩
  refine ⟨⟨w,mixed true white,mixed false black⟩,⟨{
    rot:=Equiv.refl _
    cyclic:=⟨0,fun i=>by simp only [Equiv.refl_apply,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]⟩
    a:=a ∘ orderPerm, x:=x ∘ orderPerm,y:=y ∘ orderPerm,b:=b ∘ orderPerm
    first:=fun i=>(boundaries (orderPerm i)).1
    last:=fun i=>(boundaries (orderPerm i)).2
    order:=(Tuple.monotone_sort key).strictMono_of_injective (ki.comp orderPerm.injective)
    path:=fun i=>P (orderPerm i)
    simple:=fun i=>simpP (orderPerm i)
    disjoint:=?_,colored:=?_
    }⟩⟩
  · intro i k ne
    exact Set.disjoint_left.mpr fun q hi hk => Set.disjoint_left.mp
      (W.disjoint (e.injective.ne (orderPerm.injective.ne ne))) (good _ q hi).1 (good _ q hk).1
  · intro i q hq
    have g:=good (orderPerm i) q hq
    exact ⟨lt_of_not_ge g.2.2,g.2.1,color _ _ (W.colored _ g.1).1⟩

private theorem walk_in_support {u v:Site} (p:latticeWalkGraph.Walk u v) :
    Walk {x:Site|x∈p.support} u v := by
  induction p with
  | nil => exact Walk.refl (by simp)
  | @cons a b c edge q ih =>
    have p₁:Walk {x:Site|x∈(SimpleGraph.Walk.cons edge q).support} a b :=
      (Walk.refl (by simp)).tail edge (by simp [q.start_mem_support])
    exact p₁.trans (ih.mono (by intro x h; exact List.mem_cons_of_mem _ h))

/-- Cropping at the *critical* parameter discards both uncolored
extremities. No assertion concerning their colors is required. -/
theorem relaxed_to_disk {D:ℝ→Set Site} {B:ℝ} (disks:PhysicalArm.DiskMasks D B)
    {j s t S:ℕ} (w:MixedWord j) (extend:s+1≤S)
    (wide:2*(padding B)^2*(S:ℝ)≤((t-1:ℕ):ℝ)) :
    relaxedEvent w s t ⊆ PhysicalArm.event D j (padding B*(S:ℝ)) (((t-1:ℕ):ℝ)/padding B) := by
  rintro ω ⟨H⟩
  let col (i:Fin j) : Bool :=w.val (H.rot i)
  let C (i:Fin j) : Set Site :={q:Site|ω q=col i}
  let W:ColorArmBundle (Fin j) C 0 S (t-1) := {
    region:=fun i=>{q|q∈(H.path i).support},source:=H.x,target:=H.y,disjoint:=H.disjoint,
    colored:=by
      intro i q h
      have g:=H.colored i q h
      refine ⟨g.2.2,?_⟩
      change latticeDist 0 q≤t-1
      simp only [latticeDist,sub_zero];omega
    starts:=fun i=>by simpa only [boxAround,mem_ofPred_eq,latticeDist,sub_zero] using (H.first i).2.2.trans_le extend,
    ends:=by
      intro i; simp only [latticeDist,sub_zero]; have := (H.last i).2.2;omega
    walk:=fun i=>walk_in_support _}
  obtain ⟨i,wi⟩:=w.property.1;obtain ⟨k,wk⟩:=w.property.2
  have Q:=PhysicalArm.crop_box disks (Equiv.refl _) C W col
    ⟨H.rot.symm i,by simpa only [col,Equiv.apply_symm_apply] using wi⟩
    ⟨H.rot.symm k,by simpa only [col,Equiv.apply_symm_apply] using wk⟩
    (fun _ _ h=>h) (by omega) wide
  have same:shiftConfig (0:Site) ω=ω:=by funext x;simp only [shiftConfig,zero_add]
  rwa [same] at Q

#print axioms midpoint_determines_edge
#print axioms relaxed_of_bundle
#print axioms relaxed_to_disk
end KiwiLean.R404.Triangular.Nolin
end
/-! Critical rhombus estimates for Nolin's actual endpoint-relaxed
words, from only DGLZ's fixed-inner P4 and two-scale P6. The same
fixed inner annulus controls both microscopic radii 0 and 1. -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

def weight {j:ℕ} (p:Icc (0:ℝ) 1) (w:MixedWord j) (s t:ℕ) : ℝ :=
  (siteLaw p).real (relaxedEvent w s t)

structure DiskPowers (D:ℝ→Set Site) (B C₄ C₆ β:ℝ) : Prop where
  beta_pos:0<β
  four:∀v:ℝ,2*padding B<v →
    PhysicalArm.weight D critical 4 (2*padding B) v*v^(5/4:ℝ)≤C₄
  six:∀u v:ℝ,1≤u → u<v →
    PhysicalArm.weight D critical 6 u v≤C₆*(u/v)^(2+β)
  six_nonneg:0≤C₆

private theorem outer_offset {k t:ℝ} (kp:0<k) (t2:2≤t) :
    t/(2*k)≤(t-1)/k := by
  apply (div_le_div_iff₀ (by positivity) kp).2
  nlinarith only [mul_le_mul_of_nonneg_right t2 kp.le]

theorem critical_four_words {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:DiskPowers D B C₄ C₆ β) :
    ∃K:ℝ,1≤K ∧ ∀(w:MixedWord 4)(s t:ℕ),s≤1 → 1≤t →
      weight critical w s t*(t:ℝ)^(5/4:ℝ)≤K := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  have kp:0<k:=by linarith only [k8]
  let K:=max 1 (max (C₄*(2*k)^(5/4:ℝ)) ((8*k^2)^(5/4:ℝ)))
  refine ⟨K,le_max_left _ _,?_⟩
  intro w s t s1 t1
  have tp:0<(t:ℝ):=by exact_mod_cast t1
  have sub:((t-1:ℕ):ℝ)=(t:ℝ)-1:=by rw [Nat.cast_sub t1,Nat.cast_one]
  by_cases large:8*k^2≤(t:ℝ)
  · have ksq:1≤k^2:=by nlinarith only [sq_nonneg (k-1),k8]
    have t2:2≤(t:ℝ):=by nlinarith only [large,ksq]
    have wid:2*(padding B)^2*((2:ℕ):ℝ)≤((t-1:ℕ):ℝ) := by
      rw [sub];change 2*k^2*2 ≤ (t:ℝ)-1;nlinarith only [large,ksq]
    have safe:=safe_band disks.error_nonneg (by norm_num : (1:ℝ)≤((2:ℕ):ℝ)) wid
    have sep:2*k<((t-1:ℕ):ℝ)/k := by simpa only [k,Nat.cast_ofNat,mul_comm (padding B) 2] using safe.ordered
    let P:=PhysicalArm.weight D critical 4 (2*k) (((t-1:ℕ):ℝ)/k)
    have cmp:weight critical w s t≤P := by
      simpa only [P,PhysicalArm.weight,weight,k,Nat.cast_ofNat,mul_comm (padding B) 2] using
        (measureReal_mono (μ:=siteLaw critical) (relaxed_to_disk disks w (by omega : s+1≤2) wid) (measure_ne_top _ _))
    have R:=powers.four _ sep
    have O: (t:ℝ)/(2*k)≤((t-1:ℕ):ℝ)/k := by rw [sub];exact outer_offset kp t2
    have bd:P*((t:ℝ)/(2*k))^(5/4:ℝ)≤C₄ :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) O (by norm_num))
        (show 0≤P from measureReal_nonneg)).trans R
    exact (four_cost (by positivity : 0<2*k) tp bd cmp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h:weight critical w s t≤1:=measureReal_le_one
    exact (mul_le_of_le_one_left (Real.rpow_nonneg tp.le _) h).trans
      ((Real.rpow_le_rpow tp.le (lt_of_not_ge large).le (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem critical_six_words {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:DiskPowers D B C₄ C₆ β) :
    ∃K:ℝ,0≤K ∧ ∀(w:MixedWord 6)(s t:ℕ),1≤s → s<t →
      weight critical w s t≤K*((s:ℝ)/(t:ℝ))^(2+β) := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  have kp:0<k:=by linarith only [k8]
  have k1:1≤2*k:=by linarith only [k8]
  have ex:0≤2+β:=by linarith only [powers.beta_pos]
  refine ⟨max 1 C₆*(2*(2*k)^2)^(2+β),by positivity,?_⟩
  intro w s t s1 st
  have sp:0<(s:ℝ):=by exact_mod_cast s1
  have tp:0<(t:ℝ):=by exact_mod_cast sp.trans_le (by exact_mod_cast st.le : (s:ℝ)≤(t:ℝ))
  have sub:((t-1:ℕ):ℝ)=(t:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤t),Nat.cast_one]
  have plus:((s+1:ℕ):ℝ)=(s:ℝ)+1:=by push_cast;rfl
  apply six_cost k1 ex sp tp measureReal_le_one
  intro large
  have ss:(1:ℝ)≤s:=by exact_mod_cast s1
  have t2:(2:ℝ)≤t:=by exact_mod_cast (show 2≤t by omega)
  have ksq:1≤k^2:=by nlinarith only [sq_nonneg (k-1),k8]
  have wid:2*(padding B)^2*((s+1:ℕ):ℝ)≤((t-1:ℕ):ℝ) := by
    rw [sub,plus];change 2*k^2*((s:ℝ)+1)≤(t:ℝ)-1
    nlinarith only [large,ksq,mul_le_mul_of_nonneg_left ss (sq_nonneg k)]
  have safe:=safe_band disks.error_nonneg (by rw [plus];linarith only [ss]) wid
  have R:=powers.six _ _ safe.enter safe.ordered
  have cmp:=measureReal_mono (μ:=siteLaw critical) (relaxed_to_disk disks w le_rfl wid) (measure_ne_top _ _)
  have nd:k*((s+1:ℕ):ℝ)≤(2*k)*(s:ℝ):=by rw [plus];nlinarith only [mul_le_mul_of_nonneg_left ss kp.le]
  have od:(t:ℝ)/(2*k)≤((t-1:ℕ):ℝ)/k:=by rw [sub];exact outer_offset kp t2
  have rr:(k*((s+1:ℕ):ℝ))/(((t-1:ℕ):ℝ)/k) ≤ ((2*k)*(s:ℝ))/((t:ℝ)/(2*k)) :=
    div_le_div₀ (by positivity) nd (by positivity) od
  exact cmp.trans (R.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) rr ex) powers.six_nonneg))

#print axioms critical_four_words
#print axioms critical_six_words
end KiwiLean.R404.Triangular.Nolin
end

/-! R404: realize all triangular site parameters as threshold maps
of a single independent uniform site array. Provides true monotonicity
at all parameters, without assuming near-critical RSW far beyond
the characteristic length. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KiwiLean.R404.Triangular

def shortcutUniformLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure shortcutUniformLaw := by
  constructor
  rw [shortcutUniformLaw,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

def shortcutThresholdBit (p : Set.Icc (0 : ℝ) 1) (u : ℝ) : Bool :=
  if u ≤ p.val then true else false

theorem measurable_shortcutThresholdBit (p : Set.Icc (0 : ℝ) 1) :
    Measurable (shortcutThresholdBit p) := by
  classical
  exact measurable_const.piecewise measurableSet_Iic measurable_const

theorem shortcutUniformLaw_map_thresholdBit (p : Set.Icc (0 : ℝ) 1) :
    shortcutUniformLaw.map (shortcutThresholdBit p) = bernoulliMeasure true false p := by
  have Hₜ : shortcutThresholdBit p ⁻¹' ({true} : Set Bool) = Iic p.val := by
    ext u
    by_cases h : u ≤ p.val <;> simp [shortcutThresholdBit,h]
  have H𝒻 : shortcutThresholdBit p ⁻¹' ({false} : Set Bool) = Ioi p.val := by
    ext u
    by_cases h : u ≤ p.val <;> simp [shortcutThresholdBit,h,lt_of_not_ge]
  have hT : Iic p.val ∩ Icc (0 : ℝ) 1 = Icc 0 p.val := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans p.property.2⟩⟩
  have hF : Ioi p.val ∩ Icc (0 : ℝ) 1 = Ioc p.val 1 := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,p.property.1.trans h.1.le,h.2⟩⟩
  rw [ext_iff_measureReal_singleton]
  intro v
  cases v
  · rw [map_measureReal_apply (measurable_shortcutThresholdBit p) (measurableSet_singleton false),H𝒻]
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) (by simp)]
    rw [measureReal_def,shortcutUniformLaw,Measure.restrict_apply measurableSet_Ioi,hF,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
  · rw [map_measureReal_apply (measurable_shortcutThresholdBit p) (measurableSet_singleton true),Hₜ]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) (by simp) (by simp)]
    rw [measureReal_def,shortcutUniformLaw,Measure.restrict_apply measurableSet_Iic,hT,Real.volume_Icc,
      sub_zero,ENNReal.toReal_ofReal p.property.1]

def shortcutUniformProduct : Measure (Site → ℝ) :=
  Measure.infinitePi (fun _ : Site => shortcutUniformLaw)

instance : IsProbabilityMeasure shortcutUniformProduct := by unfold shortcutUniformProduct; infer_instance

def shortcutThresholdConfig (p : Set.Icc (0 : ℝ) 1) (u : Site → ℝ) : Config :=
  fun i => shortcutThresholdBit p (u i)

theorem measurePreserving_shortcutThresholdConfig (p : Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (shortcutThresholdConfig p) shortcutUniformProduct (siteLaw p) := by
  refine ⟨Measurable.of_eval (fun i => (measurable_shortcutThresholdBit p).comp (measurable_pi_apply i)),?_⟩
  change (Measure.infinitePi (fun _ : Site => shortcutUniformLaw)).map
    (fun (u : Site → ℝ) (i : Site) => shortcutThresholdBit p (u i)) = siteLaw p
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_shortcutThresholdBit p)]
  simp only [shortcutUniformLaw_map_thresholdBit,siteLaw]

theorem shortcutThresholdConfig_increasing {p q : Set.Icc (0 : ℝ) 1} (h : p ≤ q) (u : Site → ℝ) :
    colorBelow (shortcutThresholdConfig q u) (shortcutThresholdConfig p u) := by
  intro i hi
  change shortcutThresholdBit p (u i) = true at hi
  have hP : u i ≤ p.val := by
    by_contra hn
    simp [shortcutThresholdBit,hn] at hi
  change shortcutThresholdBit q (u i) = true
  exact ite_eq_left (hP.trans h)

theorem siteLaw_real_mono_of_increasing {p q : Set.Icc (0 : ℝ) 1} (h : p ≤ q)
    {A : Set Config} (hA : MeasurableSet A) (hInc : IncreasingColors A) :
    (siteLaw p).real A ≤ (siteLaw q).real A := by
  rw [← (measurePreserving_shortcutThresholdConfig p).measureReal_preimage hA.nullMeasurableSet,
    ← (measurePreserving_shortcutThresholdConfig q).measureReal_preimage hA.nullMeasurableSet]
  exact measureReal_mono (fun u hu => hInc hu (shortcutThresholdConfig_increasing h u))

theorem siteLaw_real_antitone_of_decreasing {p q : Set.Icc (0 : ℝ) 1} (h : p ≤ q)
    {A : Set Config} (hA : MeasurableSet A)
    (hDec : ∀ ⦃old new⦄, old ∈ A → colorBelow old new → new ∈ A) :
    (siteLaw q).real A ≤ (siteLaw p).real A := by
  rw [← (measurePreserving_shortcutThresholdConfig p).measureReal_preimage hA.nullMeasurableSet,
    ← (measurePreserving_shortcutThresholdConfig q).measureReal_preimage hA.nullMeasurableSet]
  exact measureReal_mono (fun u hu => hDec hu (shortcutThresholdConfig_increasing h u))

#print axioms siteLaw_real_mono_of_increasing
#print axioms siteLaw_real_antitone_of_decreasing

end KiwiLean.R404.Triangular

/-! Nolin (3.1) is the smallest positive integer at which a literal
minority-color square crossing has small probability. No bound on L
outside a small neighborhood is postulated. The finite code at exactly
p=1/2 is never used; the extended version has the paper's value ∞. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm RectPivotal

def minority (p:Icc (0:ℝ) 1):Icc (0:ℝ) 1 := min p (unitInterval.symm p)
def below (ε:ℝ) (p:Icc (0:ℝ) 1) (n:ℕ):Prop :=
  0<n ∧ (siteLaw (minority p)).real (horizontalRect 0 0 n n)≤ε

/-- Totalization on the empty set of crossing tests uses the harmless
value 1. This case is excluded at every noncritical parameter below
by one near-critical witness and actual monotonicity. -/
def crossingLength (ε:ℝ)(p:Icc (0:ℝ) 1):ℕ :=
  if has:∃n,below ε p n then Nat.find has else 1

def extendedLength (ε:ℝ)(p:Icc (0:ℝ) 1):WithTop ℕ :=
  if p=critical then ⊤ else (crossingLength ε p:ℕ)

theorem crossingLength_pos (ε:ℝ)(p:Icc (0:ℝ) 1):0<crossingLength ε p := by
  unfold crossingLength
  split
  next h => exact (Nat.find_spec h).1
  next => decide

theorem crossingLength_min {ε:ℝ}{p:Icc (0:ℝ) 1} {n:ℕ} (h:below ε p n):
    crossingLength ε p≤n:=by
  simp only [crossingLength,dite_eq_left (show ∃m,below ε p m from ⟨n,h⟩)]
  exact Nat.find_min' _ h

theorem minority_formula (p:Icc (0:ℝ) 1):
    (minority p:ℝ)=1/2-|(p:ℝ)-1/2| := by
  by_cases low:(p:ℝ)≤1/2
  · have cmp:p≤unitInterval.symm p:=by change (p:ℝ)≤1-(p:ℝ);linarith
    rw [minority,min_eq_left cmp,abs_of_nonpos (sub_nonpos.mpr low)]
    ring
  have cmp:unitInterval.symm p≤p:=by change 1-(p:ℝ)≤(p:ℝ);linarith only [lt_of_not_ge low]
  rw [minority,min_eq_right cmp,unitInterval.coe_symm_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge low))]
  ring

theorem monotone_test {p q:Icc (0:ℝ) 1}{ε:ℝ}{n:ℕ} (cmp:minority p≤minority q)
    (test:below ε q n):below ε p n := by
  refine ⟨test.1,?_⟩
  exact (siteLaw_real_mono_of_increasing cmp
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
    (upper_increasing (upper_horizontalRect 0 0 n n))).trans test.2

end KiwiLean.R404.Triangular.Nolin
/-! Honest first-failure stopping logic on Nolin's literal Bernoulli
square test. The square drift need only be controlled at the very
first bad scale. No characteristic product, offcritical RSW, or
assumed order of the characteristic length is used here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def NoEarlier (ε:ℝ) (p:Icc (0:ℝ) 1) (t:ℕ):Prop :=
  ∀m:ℕ,m<t → ¬below ε p m

theorem NoEarlier.shrink {ε:ℝ}{p q:Icc (0:ℝ) 1}{t k:ℕ} (h:NoEarlier ε p t)
    (close:|(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)|)(kt:k≤t):NoEarlier ε q k := by
  intro m mk fail
  apply h m (mk.trans_le kt)
  apply monotone_test _ fail
  change (minority p:ℝ) ≤ (minority q:ℝ)
  rw [minority_formula,minority_formula]
  exact sub_le_sub_left close _

theorem minor_dist (p:Icc (0:ℝ) 1):|(minority p:ℝ)-(critical:ℝ)|=|(p:ℝ)-(critical:ℝ)| := by
  rw [minority_formula]
  change |1/2-|(p:ℝ)-1/2|-1/2|=|(p:ℝ)-1/2|
  rw [show (1:ℝ)/2-|(p:ℝ)-1/2|-1/2= -|(p:ℝ)-1/2| by ring,abs_neg,abs_abs]

/-- At a first bad n, |Pmin(H_n)-1/2| ≤ C|δ|n^(3/4) already
protects the entire small physical window. In particular no divergent
correlation length or existence of a first bad scale is a hypothesis. -/
theorem first_square_protects_window {ε e C:ℝ} (eps:ε<1/2)(ep:0<e)(Cp:0<C)
    (drift:∀(p:Icc (0:ℝ) 1)(n:ℕ),0<n → NoEarlier ε p n →
      |(p:ℝ)-(critical:ℝ)| *(n:ℝ)^(3/4:ℝ)≤e →
      |(siteLaw (minority p)).real (horizontalRect 0 0 n n)-
        (siteLaw critical).real (horizontalRect 0 0 n n)| ≤
        C*(|(p:ℝ)-(critical:ℝ)| *(n:ℝ)^(3/4:ℝ))) :
    ∃b:ℝ,0<b ∧ ∀(p:Icc (0:ℝ) 1)(t:ℕ),
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1) := by
  let b:=min e (((1/2:ℝ)-ε)/(2*C))
  have gap:0<(1/2:ℝ)-ε:=sub_pos.mpr eps
  have two:0<2*C:=by positivity
  refine ⟨b,lt_min ep (div_pos gap two),?_⟩
  intro p t small m mt bad
  let has:∃j:ℕ,below ε p j:=⟨m,bad⟩
  let n:=Nat.find has
  have failed:below ε p n:=Nat.find_spec has
  have nt:n≤t:=(Nat.find_min' has bad).trans (by omega)
  have first:NoEarlier ε p n:=fun j hj=>Nat.find_min has hj
  have cost:|(p:ℝ)-(critical:ℝ)| *(n:ℝ)^(3/4:ℝ)≤b:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast nt) (by norm_num))
      (abs_nonneg _)).trans small
  have h:=drift p n failed.1 first (cost.trans (min_le_left _ _))
  rw [critical_square_crossing_half failed.1] at h
  have k: (|(p:ℝ)-(critical:ℝ)| *(n:ℝ)^(3/4:ℝ))*(2*C) ≤ 1/2-ε:=
    (le_div_iff₀ two).mp (cost.trans (min_le_right _ _))
  have hz:=neg_le_abs ((siteLaw (minority p)).real (horizontalRect 0 0 n n)-1/2)
  nlinarith only [hz,h,k,failed.2,eps]

#print axioms first_square_protects_window
end KiwiLean.R404.Triangular.Nolin
/-! Critical disk bounds + Nolin's below-length comparison for ordinary
cyclic words yield the physical four/six estimates *up to the first
actual minority square*. This is not a hypothesis about δr^(3/4). -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

structure BelowLengthWords (ε G:ℝ):Prop where
  cost:1≤G
  compare:∀(j:ℕ),j=4 ∨ j=6 → ∀(w:MixedWord j)(s t:ℕ),1≤s → s+1<t →
    ∀p:Icc (0:ℝ) 1, NoEarlier ε p t → weight p w s t≤G*weight critical w s t

private theorem guard_cover4 (z:Site) {t:ℕ} (st:1+1<t) :
    {ω|Pivotal.FourBox ω z t} ⊆ shiftConfig z ⁻¹' (⋃w:MixedWord 4,relaxedEvent w 1 t) := by
  rintro ω ⟨W⟩
  let c:Fin 2 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 2 ⊕ Fin 2≃Fin 4).symm st
    (Pivotal.pivotalColors ω) W c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

private theorem guard_cover6 (z:Site) {s t:ℕ} (st:s+1<t) :
    {ω|AnnularShortcutSixArms ω z s t} ⊆ shiftConfig z ⁻¹' (⋃w:MixedWord 6,relaxedEvent w s t) := by
  rintro ω ⟨W⟩
  let c:Fin 4 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 4 ⊕ Fin 2≃Fin 6).symm st
    (fun i=>(SixArmColors ω i) ∩ {v|s≤latticeDist z v}) W c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h.1)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

private theorem guard_union {j s t:ℕ} {A:Set Config} (p:Icc (0:ℝ) 1) (z:Site)
    (cover:A ⊆ shiftConfig z ⁻¹' (⋃w:MixedWord j,relaxedEvent w s t))
    {b:ℝ} (B:∀w:MixedWord j,weight p w s t≤b) :
    (siteLaw p).real A≤(Fintype.card (MixedWord j):ℝ)*b := by
  classical
  calc (siteLaw p).real A ≤ (siteLaw p).real (shiftConfig z ⁻¹' (⋃w:MixedWord j,relaxedEvent w s t)) :=
         measureReal_mono cover (measure_ne_top _ _)
       _ = (siteLaw p).real (⋃w:MixedWord j,relaxedEvent w s t) :=
         PhysicalArm.prob_preimage p z (MeasurableSet.iUnion (fun w=>relaxed_measurable w s t))
       _ ≤ ∑w:MixedWord j,weight p w s t := measureReal_iUnion_fintype_le _
       _ ≤ ∑_:MixedWord j,b := Finset.sum_le_sum (fun w _=>B w)
       _ = _ := by simp

theorem arms_before_first_bad {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:DiskPowers D B C₄ C₆ β)
    {ε G:ℝ} (raw:BelowLengthWords ε G) :
    (∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t → ∀p:Icc (0:ℝ) 1,
      NoEarlier ε p t → ∀x:Site,(siteLaw p).real {ω|Pivotal.FourBox ω x t}≤U*(t:ℝ)^(-(5/4:ℝ))) ∧
    (∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      NoEarlier ε p t → (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β)) := by
  obtain ⟨K,K1,F⟩:=critical_four_words disks powers
  obtain ⟨J,J0,S⟩:=critical_six_words disks powers
  have Gp:=zero_lt_one.trans_le raw.cost
  classical
  let c₄:ℝ:=(Fintype.card (MixedWord 4):ℝ)
  let c₆:ℝ:=(Fintype.card (MixedWord 6):ℝ)
  refine ⟨?_,?_⟩
  · let U:=max (2^(5/4:ℝ)) (c₄*G*K)
    refine ⟨U,(Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (by norm_num)).trans (le_max_left _ _),?_⟩
    intro t t1 p near x
    have tp:0<(t:ℝ):=by exact_mod_cast t1
    by_cases wide:1+1<t
    · have h(w:MixedWord 4):weight p w 1 t≤G*(K*(t:ℝ)^(-(5/4:ℝ))) := by
        apply (raw.compare 4 (Or.inl rfl) w 1 t (by decide) wide p near).trans
        apply mul_le_mul_of_nonneg_left _ Gp.le
        rw [Real.rpow_neg tp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos tp _)]
        exact F w 1 t le_rfl t1
      have b:=guard_union p x (guard_cover4 x wide) h
      exact b.trans ((by ring : c₄*(G*(K*(t:ℝ)^(-(5/4:ℝ))))=(c₄*G*K)*(t:ℝ)^(-(5/4:ℝ))).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · rw [Real.rpow_neg tp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos tp _)]
      refine (mul_le_of_le_one_left (by positivity) measureReal_le_one).trans ?_
      exact (Real.rpow_le_rpow tp.le (by exact_mod_cast (show t≤2 by omega)) (by norm_num)).trans (le_max_left _ _)
  · let V:=max (2^(2+β)) (c₆*G*J)
    refine ⟨V,(Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _).trans (le_max_left _ _),?_⟩
    intro z s t s1 st p near
    have sp:0<(s:ℝ):=by exact_mod_cast s1
    have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
    have ex:0≤2+β:=by linarith only [powers.beta_pos]
    by_cases wide:s+1<t
    · have h(w:MixedWord 6):weight p w s t≤G*(J*((s:ℝ)/(t:ℝ))^(2+β)) :=
        (raw.compare 6 (Or.inr rfl) w s t s1 wide p near).trans (mul_le_mul_of_nonneg_left (S w s t s1 st) Gp.le)
      have b:=guard_union p z (guard_cover6 z wide) h
      exact b.trans ((by ring : c₆*(G*(J*((s:ℝ)/(t:ℝ))^(2+β)))=(c₆*G*J)*((s:ℝ)/(t:ℝ))^(2+β)).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · have low:(1:ℝ)≤2*((s:ℝ)/(t:ℝ)) := by
        rw [←mul_div_assoc,le_div_iff₀ tp,one_mul]; exact_mod_cast (show t≤2*s by omega)
      have main:=Real.one_le_rpow low ex
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (div_nonneg sp.le tp.le)] at main
      exact (measureReal_le_one.trans main).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

#print axioms arms_before_first_bad
end KiwiLean.R404.Triangular.Nolin

/-! Translating the literal colored witnesses and the actual origin four-arm
aperture, without pulling in the scaling limit for the square clock. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Clock
open KiwiLean.R398.Arm Pivotal MeasureTheory Set Function
open scoped ENNReal Classical
def boxMass (p : Icc (0:ℝ) 1) (k : ℕ) : ℝ :=
  (siteLaw p).real {ω | FourBox ω 0 k}

def Window (E K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p : Icc (0:ℝ) 1,
    |(p:ℝ)-(critical:ℝ)| *(k:ℝ)^(3/4:ℝ) ≤ E →
    boxMass p k ≤ K * (k:ℝ)^(-(5/4:ℝ))


end KiwiLean.R404.Triangular.Clock
/-! Part independent of the heavier radial Russo proof. Given its
explicit finite-rectangle estimate under four-power up to the test
scale, the real stopping variable never fails in a small δt^(3/4)
window. This module does not cite any length-product estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Filter MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology

/-- The native finite-Russo output used by the stopping argument,
with its actual local 4-box input exposed (not a uniform window). -/
def LocalSquareRusso (K B C:ℝ):Prop :=
  ∀(p:Icc (0:ℝ) 1)(n:ℕ),0<n →
    |(p:ℝ)-(critical:ℝ)| ≤ 1/4 →
    |(p:ℝ)-(critical:ℝ)| *(B*((n:ℝ)/2)^(3/4:ℝ)) ≤ 1 →
    (∀q:Icc (0:ℝ) 1,(q:ℝ)∈Ioo (min (critical:ℝ) (minority p:ℝ)) (max (critical:ℝ) (minority p:ℝ)) →
      ∀x:Site,∀k:ℕ,1≤k → k≤n → (siteLaw q).real {ω|FourBox ω x k} ≤ K*(k:ℝ)^(-(5/4:ℝ))) →
    |(siteLaw (minority p)).real (horizontalRect 0 0 n n)-
     (siteLaw critical).real (horizontalRect 0 0 n n)| ≤
      |(p:ℝ)-(critical:ℝ)| *C*((n:ℝ)+1)^(3/4:ℝ)

theorem no_early_square_of_guarded_four {ε K B C:ℝ} (eps:ε<1/2)(_B0:0≤B)(Cp:0<C)
    (control:LocalSquareRusso K B C)
    (four:∀k:ℕ,1≤k → ∀q:Icc (0:ℝ) 1,NoEarlier ε q k → ∀x:Site,
      (siteLaw q).real {ω|FourBox ω x k}≤K*(k:ℝ)^(-(5/4:ℝ))):
    ∃b:ℝ,0<b ∧ ∀(p:Icc (0:ℝ) 1)(t:ℕ),
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1) := by
  let Z:=max 1 B
  have Zp:0<Z:=zero_lt_one.trans_le (le_max_left _ _)
  let e:=min (1/4:ℝ) (1/Z)
  have ep:0<e:=lt_min (by norm_num) (one_div_pos.mpr Zp)
  apply first_square_protects_window eps ep (mul_pos Cp (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (3/4:ℝ)))
  intro p n np first small
  let δ:ℝ:=|(p:ℝ)-(critical:ℝ)|
  have d0:0≤δ:=abs_nonneg _
  have n0:0≤(n:ℝ):=Nat.cast_nonneg _
  have n1:(1:ℝ)≤n:=by exact_mod_cast np
  have nPow:1≤(n:ℝ)^(3/4:ℝ):=Real.one_le_rpow n1 (by norm_num)
  have range:δ≤1/4:=(le_mul_of_one_le_right d0 nPow).trans (small.trans (min_le_left _ _))
  have raw:δ*(n:ℝ)^(3/4:ℝ)*Z≤1:=(le_div_iff₀ Zp).mp (small.trans (min_le_right _ _))
  have budget:δ*(B*((n:ℝ)/2)^(3/4:ℝ)) ≤ 1 := by
    have rr:((n:ℝ)/2)^(3/4:ℝ)≤(n:ℝ)^(3/4:ℝ):=Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have prod:=mul_le_mul (le_max_right 1 B) rr (Real.rpow_nonneg (by positivity) _) Zp.le
    calc _ ≤ δ*(Z*(n:ℝ)^(3/4:ℝ)):=mul_le_mul_of_nonneg_left prod d0
         _ = _ := by ring
         _ ≤ 1 := raw
  apply (control p n np range budget ?_).trans
  · have grow:((n:ℝ)+1)^(3/4:ℝ) ≤ 2^(3/4:ℝ)*(n:ℝ)^(3/4:ℝ) := by
      rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤2) n0]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_left grow (mul_nonneg d0 Cp.le)).trans_eq (by ring)
  intro q hq x k kp kn
  have minorNear:(minority p:ℝ) ≤ (critical:ℝ):=by
    rw [minority_formula];change 1/2-|(p:ℝ)-1/2|≤1/2;linarith only [abs_nonneg ((p:ℝ)-1/2)]
  rw [min_eq_right minorNear,max_eq_left minorNear] at hq
  have close:|(q:ℝ)-(critical:ℝ)| ≤ |(p:ℝ)-(critical:ℝ)| := by
    rw [←minor_dist p,abs_of_nonpos (sub_nonpos.mpr hq.2.le),abs_of_nonpos (sub_nonpos.mpr minorNear)]
    linarith only [hq.1]
  exact four k kp q (first.shrink close kn) x

theorem protected_four_six_of_russo {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B)(powers:DiskPowers D B C₄ C₆ β)
    {ε G:ℝ}(eps:ε<1/2)(words:BelowLengthWords ε G)
    (calculus:∀K:ℝ,1≤K → ∃M C:ℝ,0≤M ∧ 0<C ∧ LocalSquareRusso K M C):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
      ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
        |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
        (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β) := by
  obtain ⟨⟨U,U1,four⟩,⟨V,V0,six⟩⟩:=arms_before_first_bad disks powers words
  obtain ⟨M,C,M0,Cp,control⟩:=calculus U U1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp control
    four
  have safeAt (p:Icc (0:ℝ) 1)(t:ℕ)(small:|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b):
      NoEarlier ε p t := (good p t small).shrink le_rfl (Nat.le_succ _)
  exact ⟨b,bp,⟨U,U1,fun k kp p small=>four k kp p (safeAt p k small) 0⟩,
    V,V0,fun z s t sp st p small=>six z s t sp st p (safeAt p t small)⟩

#print axioms no_early_square_of_guarded_four
#print axioms protected_four_six_of_russo
end KiwiLean.R404.Triangular.Nolin


/-! No independent characteristic-product lower bound is used. At the
actual first failing square, the Nolin below-length comparison for 4-
and 6-words supplies four-power on the entire parameter segment.
The already-native one-arm induction at r = L/2 upgrades this to the
three- and four-arm rectangle Russo estimate, ruling out first failure
through a fixed small multiple of the physical scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Filter MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal
open scoped ENNReal Classical Topology

theorem square_russo_from_critical_disk {c η:ℝ} (hc:0<c)(he:0<η)(one:DiskPrefactor c η)
    (K:ℝ)(K1:1≤K):∃M C:ℝ,0≤M ∧ 0<C ∧ LocalSquareRusso K M C := by
  obtain ⟨M,D,env⟩:=criticalEnvelope_of_disk hc he one
  let A:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D A)
  have A1:1≤A:=K1.trans (tripleCoeff_ge K1 M D)
  refine ⟨B,rectRussoConstant A,pivotalSumConstant_nonneg
    ((zero_le_one.trans A1).trans (completeCoeff_ge _ _ _)),
    rectRussoConstant_pos (zero_lt_one.trans_le A1),?_⟩
  intro p n np δRange small four
  have ready:FourReady (minority p) ((n:ℝ)/2) K M D:=by
    refine ⟨(minor_dist p).le.trans δRange,?_,?_⟩
    · simpa only [minor_dist] using small
    intro q hq x k kp limit
    have rk:(k:ℝ)≤n:=by linarith only [limit]
    exact four q hq x k kp (by exact_mod_cast rk)
  have drift:=rect_crossing_probability_difference np np (by omega) (by omega) critical (minority p)
    (K:=A) (fun u hu=>ready.rectangle env K1 (q:=minority p) le_rfl hu
      (by rw [max_self];linarith : (((max n n):ℕ):ℝ) ≤ 2*((n:ℝ)/2)))
  simpa only [minor_dist,max_self] using drift

theorem windows_from_below_length_only {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B)(powers:DiskPowers D B C₄ C₆ β)
    {ε G:ℝ}(eps:ε<1/2)(words:BelowLengthWords ε G)
    {c η:ℝ} (hc:0<c)(he:0<η)(one:DiskPrefactor c η):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
      ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
        |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
        (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β) :=
  protected_four_six_of_russo disks powers eps words (square_russo_from_critical_disk hc he one)

#print axioms square_russo_from_critical_disk
#print axioms windows_from_below_length_only
end KiwiLean.R404.Triangular.Nolin

noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm
structure PaperArmUpper (D:ℝ→Set Site) : Prop where
  fixed_four:∀u:ℝ,1≤u → ∃c:ℝ,∀ᶠ v:ℝ in atTop,
    PhysicalArm.weight D critical 4 u v * v^(5/4:ℝ)≤c
  ratio_six:∀ε:ℝ,0<ε → ∃d:ℝ,0<d ∧ ∀u v:ℝ,1≤u → u<v → u/v≤d →
    PhysicalArm.weight D critical 6 u v≤(u/v)^(35/12-ε)

theorem disk_powers_of_paper {D:ℝ→Set Site} {B:ℝ} (b0:0≤B)
    (raw:PaperArmUpper D) {β:ℝ} (bp:0<β) (b1:β<11/12) :
    ∃C₄ C₆:ℝ,DiskPowers D B C₄ C₆ β := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight b0
  have k1:1≤2*k:=by linarith
  obtain ⟨c,large⟩:=raw.fixed_four _ k1
  obtain ⟨V,H⟩:=eventually_atTop.1 large
  let e:=35/12-(2+β)
  have ep:0<e:=by dsimp only [e];linarith
  obtain ⟨d,dp,S⟩:=raw.ratio_six _ ep
  let c₆:=max 1 ((d^(2+β))⁻¹)
  have c1:1≤c₆:=le_max_left _ _
  refine ⟨max c ((max V 1)^(5/4:ℝ)),c₆,bp,?_,?_,zero_le_one.trans c1⟩
  · intro v kv
    by_cases ok:V≤v
    · exact (H _ ok).trans (le_max_left _ _)
    · have vp:0<v:=by change 2*k<v at kv;linarith
      exact ((mul_le_of_le_one_left (Real.rpow_nonneg vp.le _) (show PhysicalArm.weight D critical 4 (2*k) v≤1 from measureReal_le_one)).trans
        (Real.rpow_le_rpow vp.le ((lt_of_not_ge ok).le.trans (le_max_left _ _)) (by norm_num))).trans (le_max_right _ _)
  · intro u v u1 uv
    have up:0<u:=zero_lt_one.trans_le u1
    have vp:=up.trans uv
    have x0:0<u/v:=div_pos up vp
    have pow0:=Real.rpow_pos_of_pos x0 (2+β)
    by_cases small:u/v≤d
    · have F:=S u v u1 uv small
      rw [show 35/12-e=2+β by dsimp only [e];ring] at F
      exact F.trans (le_mul_of_one_le_left pow0.le c1)
    · have large:d≤u/v := (lt_of_not_ge small).le
      have P := Real.rpow_le_rpow dp.le large (by linarith : 0≤2+β)
      have dd:=Real.rpow_pos_of_pos dp (2+β)
      apply (show PhysicalArm.weight D critical 6 u v≤1 from measureReal_le_one).trans
      calc (1:ℝ) = (d^(2+β))⁻¹ * d^(2+β) := (inv_mul_cancel₀ dd.ne').symm
           _ ≤ c₆*(u/v)^(2+β) := mul_le_mul (le_max_right _ _) P dd.le (zero_le_one.trans c1)

end KiwiLean.R404.Triangular.Nolin


/-! Nolin's Theorem 26 has a word-dependent minimum inner radius.
The finite number of 4/6 words permits one integer threshold N.
Here that exact restriction is retained: small original radii are
cropped to N and absorbed into a constant, rather than silently
asking for the literature estimate starting at radius one. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology

structure HighStartWords (N:ℕ)(ε G:ℝ):Prop where
  cost:1≤G
  compare:∀(j:ℕ),j=4 ∨ j=6 → ∀(w:MixedWord j)(s t:ℕ),N≤s→s+1<t→
    ∀p:Icc (0:ℝ) 1,NoEarlier ε p t→weight p w s t≤G*weight critical w s t

theorem critical_four_fixed_start {D:ℝ→Set Site} {B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D)(N:ℕ):
    ∃K:ℝ,1≤K ∧ ∀(w:MixedWord 4)(t:ℕ),1≤t →
      weight critical w N t*(t:ℝ)^(5/4:ℝ)≤K := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  have kp:0<k:=by linarith
  let u:=k*((N:ℝ)+1)
  have u1:1≤u:=by
    dsimp only [u]
    nlinarith only [k8,mul_nonneg kp.le (Nat.cast_nonneg N)]
  obtain ⟨C,VL⟩:=raw.fixed_four u u1
  obtain ⟨V,beyond⟩:=eventually_atTop.1 VL
  let T:=max 2 (max (2*k^2*((N:ℝ)+1)+2) (V*k+2))
  refine ⟨max 1 (max (C*(2*k)^(5/4:ℝ)) (T^(5/4:ℝ))),le_max_left _ _,?_⟩
  intro w t t1
  have tp:0<(t:ℝ):=by exact_mod_cast t1
  have bt:((t-1:ℕ):ℝ)=(t:ℝ)-1:=by rw [Nat.cast_sub t1,Nat.cast_one]
  by_cases large:T≤(t:ℝ)
  · have T2:2≤(t:ℝ):=(le_max_left _ _).trans large
    have Ts:=((le_max_left (2*k^2*((N:ℝ)+1)+2) (V*k+2)).trans (le_max_right 2 _)).trans large
    have Tv:=((le_max_right (2*k^2*((N:ℝ)+1)+2) (V*k+2)).trans (le_max_right 2 _)).trans large
    have wid:2*(padding B)^2*((N+1:ℕ):ℝ)≤((t-1:ℕ):ℝ):=by
      rw [bt,Nat.cast_add,Nat.cast_one];change 2*k^2*((N:ℝ)+1)≤(t:ℝ)-1;linarith
    have R:=beyond (((t-1:ℕ):ℝ)/k) (by rw [bt];apply (le_div_iff₀ kp).mpr;linarith only [Tv])
    let P:=PhysicalArm.weight D critical 4 u (((t-1:ℕ):ℝ)/k)
    have cmp:weight critical w N t≤P:=by
      simpa only [P,PhysicalArm.weight,weight,u,k,Nat.cast_add,Nat.cast_one] using
        (measureReal_mono (μ:=siteLaw critical) (relaxed_to_disk disks w (le_rfl : N+1≤N+1) wid) (measure_ne_top _ _))
    have O:(t:ℝ)/(2*k)≤((t-1:ℕ):ℝ)/k:=by
      rw [bt];apply (div_le_div_iff₀ (by positivity) kp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right T2 kp.le]
    have bd:P*((t:ℝ)/(2*k))^(5/4:ℝ)≤C:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) O (by norm_num)) (show 0≤P from measureReal_nonneg)).trans R
    exact (four_cost (by positivity : 0<2*k) tp bd cmp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg tp.le _) (show weight critical w N t≤1 from measureReal_le_one)).trans
      ((Real.rpow_le_rpow tp.le (lt_of_not_ge large).le (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _)))

private def startLater {ι:Type*}{C:ι→Set Site}{z:Site}{s S t:ℕ}(w:ColorArmBundle ι C z s t)
    (larger:s≤S):ColorArmBundle ι C z S t:={w with
    starts:=fun i=> (show latticeDist z (w.source i)≤s from w.starts i).trans larger}

theorem cropped_four {N t:ℕ}(hN:1≤N)(sep:N+1<t)(z:Site):
    {ω|Pivotal.FourBox ω z t}⊆shiftConfig z ⁻¹' (⋃w:MixedWord 4,relaxedEvent w N t):=by
  rintro ω ⟨W⟩
  let c:Fin 2 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 2 ⊕ Fin 2≃Fin 4).symm sep
    (Pivotal.pivotalColors ω) (startLater W hN) c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

theorem cropped_six {s t N:ℕ}(sep:max N s+1<t)(z:Site):
    {ω|AnnularShortcutSixArms ω z s t}⊆shiftConfig z ⁻¹' (⋃w:MixedWord 6,relaxedEvent w (max N s) t):=by
  rintro ω ⟨W⟩
  let c:Fin 4 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 4 ⊕ Fin 2≃Fin 6).symm sep
    (fun i=>(SixArmColors ω i) ∩ {v|s≤latticeDist z v}) (startLater W (le_max_right N s))
    c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩ (by rintro (i|i) q h <;> exact h.1)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

theorem sum_late_words {j s t:ℕ}{E:Set Config} (p:Icc (0:ℝ) 1)(z:Site)
    (sub:E⊆shiftConfig z ⁻¹' (⋃w:MixedWord j,relaxedEvent w s t)){b:ℝ}
    (bd:∀w:MixedWord j,weight p w s t≤b):(siteLaw p).real E≤(Fintype.card (MixedWord j):ℝ)*b:=by
  classical
  calc _≤(siteLaw p).real (shiftConfig z ⁻¹' (⋃w:MixedWord j,relaxedEvent w s t)):=measureReal_mono sub (measure_ne_top _ _)
       _=(siteLaw p).real (⋃w:MixedWord j,relaxedEvent w s t):=PhysicalArm.prob_preimage p z (MeasurableSet.iUnion (fun w=>relaxed_measurable w s t))
       _≤∑w:MixedWord j,weight p w s t:=measureReal_iUnion_fintype_le _
       _≤∑_:MixedWord j,b:=Finset.sum_le_sum (fun w _=>bd w)
       _=_:=by simp

#print axioms critical_four_fixed_start
#print axioms cropped_four
#print axioms cropped_six
end KiwiLean.R404.Triangular.Nolin

/-! Closing the physical narrow window from the actual finite small
start range present in Nolin, not a comparison for unavailable radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology

theorem actual_arms_from_high_starts {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){N:ℕ}(N1:1≤N){ε G β:ℝ}(word:HighStartWords N ε G)
    (b0:0<β)(b1:β<11/12):
    (∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t→∀p:Icc (0:ℝ) 1,NoEarlier ε p t→∀x:Site,
       (siteLaw p).real {ω|Pivotal.FourBox ω x t}≤U*(t:ℝ)^(-(5/4:ℝ))) ∧
    (∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1, NoEarlier ε p t →
       (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β)):=by
  obtain ⟨_,_,powers⟩:=disk_powers_of_paper disks.error_nonneg raw b0 b1
  obtain ⟨K,K1,F⟩:=critical_four_fixed_start disks raw N
  obtain ⟨J,J0,S⟩:=critical_six_words disks powers
  have G0:=zero_le_one.trans word.cost
  let a:ℝ:=(N:ℝ)+1
  have ap:0<a:=by dsimp only [a];positivity
  have a1:1≤a:=by dsimp only [a];linarith only [Nat.cast_nonneg (α:=ℝ) N]
  have e0:0≤2+β:=by linarith
  let d4:ℝ:=(Fintype.card (MixedWord 4):ℝ)
  let d6:ℝ:=(Fintype.card (MixedWord 6):ℝ)
  constructor
  · let U:=max (a^(5/4:ℝ)) (d4*G*K)
    refine ⟨U,(Real.one_le_rpow a1 (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _),?_⟩
    intro t t1 p hp x
    have pt:0<(t:ℝ):=by exact_mod_cast t1
    by_cases large:N+1<t
    · have h(w:MixedWord 4):weight p w N t≤G*(K*(t:ℝ)^(-(5/4:ℝ))):=by
        apply (word.compare 4 (Or.inl rfl) w N t le_rfl large p hp).trans
        apply mul_le_mul_of_nonneg_left _ G0
        rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
        exact F w t t1
      have v:=sum_late_words p x (cropped_four N1 large x) h
      exact v.trans ((by ring : d4*(G*(K*(t:ℝ)^(-(5/4:ℝ))))=(d4*G*K)*(t:ℝ)^(-(5/4:ℝ))).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
      refine (mul_le_of_le_one_left (by positivity) measureReal_le_one).trans ?_
      apply (Real.rpow_le_rpow pt.le _ (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _)
      dsimp only [a];exact_mod_cast (show t≤N+1 by omega)
  · let W:=max 1 (d6*G*J)
    have W1:1≤W:=le_max_left _ _
    let V:=W*a^(2+β)
    refine ⟨V,mul_nonneg (zero_le_one.trans W1) (Real.rpow_nonneg ap.le _),?_⟩
    intro z s t s1 st p hp
    have sp:0<(s:ℝ):=by exact_mod_cast s1
    have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
    have small:(max N s:ℕ)+1≤(N+1)*s:=by
      rcases le_total N s with hs|hn
      · rw [max_eq_right hs,Nat.add_mul,one_mul]
        have :=Nat.mul_le_mul N1 s1
        omega
      · rw [max_eq_left hn]
        exact le_trans (by omega : N+1≤(N+1)*1) (Nat.mul_le_mul_left _ s1)
    have ratio:((max N s:ℕ):ℝ)/(t:ℝ)≤a*((s:ℝ)/(t:ℝ)):=by
      rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ tp.le
      dsimp only [a];exact_mod_cast (show max N s≤(N+1)*s by omega)
    by_cases large:max N s+1<t
    · have normed(w:MixedWord 6):weight p w (max N s) t≤G*(J*(a^(2+β)*((s:ℝ)/(t:ℝ))^(2+β))):=by
        apply (word.compare 6 (Or.inr rfl) w _ t (le_max_left _ _) large p hp).trans
        apply mul_le_mul_of_nonneg_left _ G0
        apply (S w _ t (s1.trans (le_max_right _ _)) (by omega)).trans
        apply mul_le_mul_of_nonneg_left _ J0
        rw [←Real.mul_rpow ap.le (div_nonneg sp.le tp.le)]
        exact Real.rpow_le_rpow (by positivity) ratio e0
      have v:=sum_late_words p z (cropped_six large z) normed
      calc _ ≤ d6*(G*(J*(a^(2+β)*((s:ℝ)/(t:ℝ))^(2+β)))):=v
           _ = ((d6*G*J)*a^(2+β))*((s:ℝ)/(t:ℝ))^(2+β):=by ring
           _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ap.le _)) (by positivity)
    · have one:1≤a*((s:ℝ)/(t:ℝ)):=by
        rw [←mul_div_assoc,le_div_iff₀ tp,one_mul]
        dsimp only [a];exact_mod_cast (show t≤(N+1)*s by omega)
      have bound:=Real.one_le_rpow one e0
      rw [Real.mul_rpow ap.le (div_nonneg sp.le tp.le)] at bound
      exact (measureReal_le_one.trans bound).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.rpow_nonneg ap.le _) W1) (by positivity))

theorem window_from_nolin_minimum_start {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){N:ℕ}(N1:1≤N){ε G β:ℝ}(eps:ε<1/2)(word:HighStartWords N ε G)
    (b0:0<β)(b1:β<11/12){c η:ℝ}(hc:0<c)(he:0<η)(one:DiskPrefactor c η):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
    ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β):=by
  obtain ⟨⟨U,U1,four⟩,⟨V,V0,six⟩⟩:=actual_arms_from_high_starts disks raw N1 word b0 b1
  obtain ⟨M,C,M0,Cp,control⟩:=square_russo_from_critical_disk hc he one U U1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp control four
  have keeps (p:Icc (0:ℝ) 1)(t:ℕ)(small:|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b):
      NoEarlier ε p t:=(good p t small).shrink le_rfl (Nat.le_succ _)
  exact ⟨b,bp,⟨U,U1,fun k kp p small=>four k kp p (keeps p k small) 0⟩,V,V0,
    fun z s t sp st p small=>six z s t sp st p (keeps p t small)⟩

#print axioms actual_arms_from_high_starts
#print axioms window_from_nolin_minimum_start
end KiwiLean.R404.Triangular.Nolin

/-! Literal first bad square, with infinity on the empty set, and
word-specific constants/minimum inner radii as in Nolin 2008, Thm 26.
Only homogeneous laws versus the fair law are required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def firstSquareLength (ε:ℝ)(p:Icc (0:ℝ) 1):WithTop ℕ:=
  if h:∃n,below ε p n then (Nat.find h:ℕ) else ⊤

theorem noEarlier_iff_le_firstSquare (ε:ℝ)(p:Icc (0:ℝ) 1)(t:ℕ):
    NoEarlier ε p t ↔ (t:WithTop ℕ)≤firstSquareLength ε p:=by
  by_cases H:∃n,below ε p n
  · rw [firstSquareLength,dite_eq_left H]
    constructor
    · intro early
      have ht:t≤Nat.find H:=by
        by_contra! less
        exact early _ less (Nat.find_spec H)
      exact_mod_cast ht
    · intro cast n nt
      have ht:t≤Nat.find H:=by exact_mod_cast cast
      exact Nat.find_min H (nt.trans_le ht)
  · rw [firstSquareLength,dite_eq_right H]
    exact ⟨fun _=>le_top,fun _ n _ hit=>H ⟨n,hit⟩⟩

def QualifiedWord (ε:ℝ){j:ℕ}(w:MixedWord j):Prop:=
  ∃N:ℕ,∃G:ℝ,∀(s t:ℕ),N≤s→s+1<t→∀p:Icc (0:ℝ) 1,p≠critical→
    (t:WithTop ℕ)≤firstSquareLength ε p → weight p w s t≤G*weight critical w s t

private theorem finite_arity_constants {ε:ℝ}{j:ℕ}(each:∀w:MixedWord j,QualifiedWord ε w):
    ∃N:ℕ,∃G:ℝ,1≤N ∧ 1≤G ∧ ∀(w:MixedWord j)(s t:ℕ),N≤s→s+1<t→
      ∀p:Icc (0:ℝ) 1,NoEarlier ε p t→weight p w s t≤G*weight critical w s t:=by
  classical
  choose counts cost good using each
  let N:=1+∑w,counts w
  let G:ℝ:=1+∑w,|cost w|
  have N1:1≤N:=by dsimp only [N];omega
  have G1:1≤G:=by dsimp only [G];linarith only [Finset.sum_nonneg (s:=Finset.univ) (fun w _=>abs_nonneg (cost w))]
  refine ⟨N,G,N1,G1,?_⟩
  intro w s t ns st p h
  by_cases ref:p=critical
  · subst p;exact le_mul_of_one_le_left measureReal_nonneg G1
  have ns':counts w≤s:=by
    have le:counts w≤∑v,counts v:=Finset.single_le_sum (f:=counts) (fun _ _=>Nat.zero_le _) (Finset.mem_univ w)
    dsimp only [N] at ns;omega
  have upper:cost w≤G:=by
    have le:|cost w|≤∑v,|cost v|:=Finset.single_le_sum (f:=fun v=>|cost v|) (fun _ _=>abs_nonneg _) (Finset.mem_univ w)
    dsimp only [G];linarith only [le,le_abs_self (cost w)]
  exact (good w s t ns' st p ref ((noEarlier_iff_le_firstSquare ε p t).1 h)).trans
    (mul_le_mul_of_nonneg_right upper measureReal_nonneg)

theorem high_start_of_nolin_words {ε:ℝ} (four:∀w:MixedWord 4,QualifiedWord ε w)
    (six:∀w:MixedWord 6,QualifiedWord ε w):
    ∃N:ℕ,∃G:ℝ,1≤N ∧ HighStartWords N ε G:=by
  obtain ⟨N,G,N1,G1,g⟩:=finite_arity_constants four
  obtain ⟨M,F,_M1,_F1,f⟩:=finite_arity_constants six
  refine ⟨max N M,max G F,N1.trans (le_max_left _ _),⟨G1.trans (le_max_left _ _),?_⟩⟩
  intro j which w s t sz gap p good
  rcases which with rfl|rfl
  · exact (g w s t ((le_max_left N M).trans sz) gap p good).trans
      (mul_le_mul_of_nonneg_right (le_max_left G F) measureReal_nonneg)
  · exact (f w s t ((le_max_right N M).trans sz) gap p good).trans
      (mul_le_mul_of_nonneg_right (le_max_right G F) measureReal_nonneg)

theorem windows_from_published_word_ranges {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){ε β:ℝ}(eps:ε<1/2)(four:∀w:MixedWord 4,QualifiedWord ε w)
    (six:∀w:MixedWord 6,QualifiedWord ε w)(b0:0<β)(b1:β<11/12)
    {c η:ℝ}(hc:0<c)(he:0<η)(one:DiskPrefactor c η):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
    ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β):=by
  obtain ⟨N,G,N1,words⟩:=high_start_of_nolin_words four six
  exact window_from_nolin_minimum_start disks raw N1 eps words b0 b1 hc he one

#print axioms noEarlier_iff_le_firstSquare
#print axioms high_start_of_nolin_words
#print axioms windows_from_published_word_ranges
end KiwiLean.R404.Triangular.Nolin

/-! The physical four/six stopping argument needs only two-sided
critical one-arm power order, not an amplitude, rate, or even a
limiting prefactor for the one-arm probability. The uniform annular
circuit factor here is the established fair lattice theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Pivotal
open Real Set Filter MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem critical_envelope_from_two_sided_order {a₀ B:ℝ} (a0:0<a₀)
    (band:∀ᶠ u:ℝ in atTop, a₀≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤B):
    ∃ M D:ℝ,CriticalEnvelope M D:=by
  obtain ⟨q,qp,circ⟩:=RecordCross.critical_wired_annular_circuits
  obtain ⟨x,hx⟩:=eventually_atTop.1 band
  let d := max x 65536
  have d0 : 65536 ≤ d := le_max_right _ _
  have dp : 0 < d := by linarith
  have a : 0 ≤ armExponent := by norm_num [armExponent]
  refine ⟨max (d^armExponent) B,a₀*d^(-armExponent)*q,?_,?_,?_,?_⟩
  · exact (Real.rpow_le_rpow (by norm_num) d0 a).trans (le_max_left _ _)
  · exact mul_pos (mul_pos a0 (Real.rpow_pos_of_pos dp _)) qp
  · intro u hu
    by_cases small : u ≤ d
    · have le : euclideanArmProb critical u ≤ 1 := measureReal_le_one
      exact (mul_le_of_le_one_right (Real.rpow_nonneg hu.le _) le).trans
        ((Real.rpow_le_rpow hu.le small a).trans (le_max_left _ _))
    exact (hx u ((le_max_left x 65536).trans (not_le.mp small).le )).2.trans (le_max_right _ _)
  intro s hs
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have sp : 0 < (s:ℝ) := zero_lt_one.trans_le s1
  have sd := mul_pos dp sp
  have low := (hx (d*s) ((le_max_left x 65536).trans (le_mul_of_one_le_right dp.le s1))).1
  have contain : {ω | EuclideanArm (d*s) ω} ⊆ fullPlaneArm 0 (20*s+1) := by
    rintro ω ⟨z,hz,far⟩
    refine ⟨z,?_,mem_originCluster_iff_walk.mp hz⟩
    have le : 20*(s:ℝ) + 1 ≤ (latticeDist 0 z:ℝ) := by
      linarith only [s1,mul_le_mul_of_nonneg_right d0 sp.le,far,
        euclideanRadius_le_two_latticeDist_zero z]
    exact_mod_cast le
  have point : a₀*d^(-armExponent)*(s:ℝ)^(-armExponent) ≤
      (siteLaw critical).real (fullPlaneArm 0 (20*s+1)) := by
    refine le_trans ?_ (measureReal_mono (μ := siteLaw critical) contain (measure_ne_top _ _))
    rw [mul_assoc,← Real.mul_rpow dp.le sp.le,Real.rpow_neg sd.le,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos sd _)).2 (by rw [mul_comm];exact low)
  rw [mul_right_comm _ (q)]
  exact mul_le_mul point (circ s (by omega)) (by positivity) measureReal_nonneg


#print axioms critical_envelope_from_two_sided_order
end KiwiLean.R404.Triangular.Pivotal

namespace KiwiLean.R404.Triangular.Nolin
open Real Set Filter MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal
open scoped ENNReal Classical Topology

theorem square_russo_of_onearm_order {a B:ℝ}(ap:0<a)
    (band:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤B)
    (K:ℝ)(K1:1≤K):∃M C:ℝ,0≤M ∧ 0<C ∧ LocalSquareRusso K M C:=by
  obtain ⟨M,D,env⟩:=critical_envelope_from_two_sided_order ap band
  let A:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D A)
  have A1:1≤A:=K1.trans (tripleCoeff_ge K1 M D)
  refine ⟨B,rectRussoConstant A,pivotalSumConstant_nonneg
    ((zero_le_one.trans A1).trans (completeCoeff_ge _ _ _)),
    rectRussoConstant_pos (zero_lt_one.trans_le A1),?_⟩
  intro p n np δRange small four
  have ready:FourReady (minority p) ((n:ℝ)/2) K M D:=by
    refine ⟨(minor_dist p).le.trans δRange,?_,?_⟩
    · simpa only [minor_dist] using small
    intro q hq x k kp limit
    have rk:(k:ℝ)≤n:=by linarith only [limit]
    exact four q hq x k kp (by exact_mod_cast rk)
  have drift:=rect_crossing_probability_difference np np (by omega) (by omega) critical (minority p)
    (K:=A) (fun u hu=>ready.rectangle env K1 (q:=minority p) le_rfl hu
      (by rw [max_self];linarith : (((max n n):ℕ):ℝ) ≤ 2*((n:ℝ)/2)))
  simpa only [minor_dist,max_self] using drift


#print axioms square_russo_of_onearm_order
end KiwiLean.R404.Triangular.Nolin



/-! Final physical local-window supplier. The critical one-arm input
is two-sided order only; an exact sharp disk limit is a corollary.
All word constants and admissible starting scales may vary with the
word, and the six-arm exponent stays any beta below 11/12. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem physical_windows_from_critical_orders {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){ε β:ℝ}(eps:ε<1/2)(four:∀w:MixedWord 4,QualifiedWord ε w)
    (six:∀w:MixedWord 6,QualifiedWord ε w)(b0:0<β)(b1:β<11/12)
    {a U₀:ℝ}(ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤U₀):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
    ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β):=by
  obtain ⟨N,G,N1,words⟩:=high_start_of_nolin_words four six
  obtain ⟨⟨U,U1,box⟩,⟨V,V0,h6⟩⟩:=actual_arms_from_high_starts disks raw N1 words b0 b1
  obtain ⟨M,C,M0,Cp,russo⟩:=square_russo_of_onearm_order ap one U U1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp russo box
  have keep (p:Icc (0:ℝ) 1)(t:ℕ)(small:|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b):
      NoEarlier ε p t:=(good p t small).shrink le_rfl (Nat.le_succ _)
  exact ⟨b,bp,⟨U,U1,fun k kp p small=>box k kp p (keep p k small) 0⟩,V,V0,
    fun z s t sp st p small=>h6 z s t sp st p (keep p t small)⟩

theorem physical_windows_from_disk_limit {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){ε β:ℝ}(eps:ε<1/2)(four:∀w:MixedWord 4,QualifiedWord ε w)
    (six:∀w:MixedWord 6,QualifiedWord ε w)(b0:0<β)(b1:β<11/12){c:ℝ}(hc:0<c)
    (lim:Tendsto (fun u:ℝ=>u^armExponent*diskProb u) atTop (𝓝 c)):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
    ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β):=by
  apply physical_windows_from_critical_orders disks raw eps four six b0 b1 (half_pos hc) (U₀:=c+1)
  filter_upwards [lim.eventually (eventually_gt_nhds (half_lt_self hc)),lim.eventually (eventually_lt_nhds (lt_add_one c))] with u hu hb
  exact ⟨hu.le,hb.le⟩

#print axioms physical_windows_from_critical_orders
#print axioms physical_windows_from_disk_limit
end KiwiLean.R404.Triangular.Nolin

/-! The Nolin word estimates need be known only for
0<p<1/2. Their positive-bias companions and both deterministic
endpoints are consequences of the actual product law, not separate
inputs. The cutoff is the true first failure in the minority color. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set MeasureTheory Filter KiwiLean.R398 KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def oppositeWord {j:ℕ}(w:MixedWord j):MixedWord j:=
  ⟨fun i=>!(w.val i), by obtain ⟨i,h⟩:=w.property.2;exact ⟨i,by change (!(w.val i))=true;rw [h];rfl⟩,
    by obtain ⟨i,h⟩:=w.property.1;exact ⟨i,by change (!(w.val i))=false;rw [h];rfl⟩⟩
theorem opposite_twice {j:ℕ}(w:MixedWord j):oppositeWord (oppositeWord w)=w:=by
  apply Subtype.ext;funext i;exact Bool.not_not _

private theorem flip_relaxed {j s t:ℕ}{w:MixedWord j}{ω:Config}(H:ω∈relaxedEvent w s t):
    flipColors ω∈relaxedEvent (oppositeWord w) s t:=by
  obtain ⟨H⟩:=H
  refine ⟨⟨H.rot,H.cyclic,H.a,H.x,H.y,H.b,H.first,H.last,H.order,H.path,H.simple,H.disjoint,?_⟩⟩
  intro i x mem
  obtain ⟨lo,hi,col⟩:=H.colored i x mem
  exact ⟨lo,hi,congrArg Bool.not col⟩

theorem reflected_word_probability (p:Icc (0:ℝ) 1){j:ℕ}(w:MixedWord j)(s t:ℕ):
    weight (unitInterval.symm p) w s t=weight p (oppositeWord w) s t:=by
  unfold weight
  rw [←(Pivotal.measurePreserving_flipColors p).measureReal_preimage (relaxed_measurable w s t).nullMeasurableSet]
  apply congrArg (siteLaw p).real
  ext ω
  constructor
  · intro h
    have H:=flip_relaxed (show flipColors ω∈relaxedEvent w s t from h)
    have invol:flipColors (flipColors ω)=ω:=by funext x;exact Bool.not_not _
    rwa [invol] at H
  · intro h
    change flipColors ω∈relaxedEvent w s t
    simpa only [opposite_twice] using flip_relaxed h

theorem zero_law_mixed (p:Icc (0:ℝ) 1)(zero:(p:ℝ)=0){j:ℕ}(w:MixedWord j)(s t:ℕ):
    weight p w s t=0:=by
  have none:(siteLaw p) (⋃z:Site,{ω:Config|ω z=true})=0:=measure_iUnion_null (fun z=>
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ((open_site_mass p z).trans zero))
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  apply measure_mono_null _ none
  rintro ω ⟨H⟩
  obtain ⟨k,white⟩:=w.property.1
  let i:=H.rot.symm k
  have c:= (H.colored i (H.x i) (H.path i).start_mem_support).2.2
  exact mem_iUnion.mpr ⟨H.x i,by
    change ω (H.x i)=true
    simpa only [i,H.rot.apply_symm_apply,white] using c⟩

theorem first_range_reflect (ε:ℝ)(p:Icc (0:ℝ) 1)(t:ℕ):
    (t:WithTop ℕ)≤firstSquareLength ε (unitInterval.symm p) ↔ (t:WithTop ℕ)≤firstSquareLength ε p:=by
  rw [←noEarlier_iff_le_firstSquare,←noEarlier_iff_le_firstSquare]
  simp only [NoEarlier,below,minority,unitInterval.symm_symm,min_comm (unitInterval.symm p) p]

def SubcriticalWord (ε:ℝ){j:ℕ}(w:MixedWord j):Prop:=
  ∃N:ℕ,∃G:ℝ,∀(s t:ℕ),N≤s→s+1<t→∀p:Icc (0:ℝ) 1,0<(p:ℝ)→(p:ℝ)<1/2→
    (t:WithTop ℕ)≤firstSquareLength ε p→weight p w s t≤G*weight critical w s t

theorem two_biases_from_one {ε:ℝ}{j:ℕ}(w:MixedWord j)(sub:SubcriticalWord ε w)
    (opp:SubcriticalWord ε (oppositeWord w)):QualifiedWord ε w:=by
  obtain ⟨N,G,h⟩:=sub
  obtain ⟨M,F,g⟩:=opp
  let C:=max 1 (max G F)
  have C0:0≤C:=zero_le_one.trans (le_max_left _ _)
  have Gc:G≤C:=(le_max_left G F).trans (le_max_right _ _)
  have Fc:F≤C:=(le_max_right G F).trans (le_max_right _ _)
  refine ⟨max N M,C,?_⟩
  intro s t start sep p noncrit inRange
  have neq:(p:ℝ)≠1/2:=fun e=>noncrit (Subtype.ext e)
  by_cases low:(p:ℝ)<1/2
  · rcases p.property.1.eq_or_lt with hz|pos
    · rw [zero_law_mixed p hz.symm];exact mul_nonneg C0 measureReal_nonneg
    exact (h s t ((le_max_left N M).trans start) sep p pos low inRange).trans
      (mul_le_mul_of_nonneg_right Gc measureReal_nonneg)
  · let q:=unitInterval.symm p
    have rev:weight p w s t=weight q (oppositeWord w) s t:=by
      simpa only [q,unitInterval.symm_symm] using reflected_word_probability q w s t
    rw [rev]
    rcases q.property.1.eq_or_lt with hz|pos
    · rw [zero_law_mixed q hz.symm];exact mul_nonneg C0 measureReal_nonneg
    have qlo:(q:ℝ)<1/2:=by
      change 1-(p:ℝ)<1/2;linarith only [lt_of_le_of_ne (le_of_not_gt low) neq.symm]
    have fair:unitInterval.symm critical=critical:=by apply Subtype.ext;norm_num [critical,unitInterval.symm]
    have same:weight critical (oppositeWord w) s t=weight critical w s t:=by
      rw [←reflected_word_probability,fair]
    have upper:=g s t ((le_max_right N M).trans start) sep q pos qlo ((first_range_reflect ε p t).2 inRange)
    rw [same] at upper
    exact upper.trans (mul_le_mul_of_nonneg_right Fc measureReal_nonneg)

#print axioms reflected_word_probability
#print axioms zero_law_mixed
#print axioms two_biases_from_one
end KiwiLean.R404.Triangular.Nolin


/-! Genuine four-arm-only route, independent of any hypothesis about
six arms (including their critical probability). This suffices for
bulk rectangle drift, Fisher trials, and the positive marked record.
Constants and first admissible scales can vary with each four-word. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology BigOperators

def FixedFourOrder (D:ℝ→Set Site):Prop:=
  ∀u:ℝ,1≤u→∃C:ℝ,∀ᶠ v:ℝ in atTop,PhysicalArm.weight D critical 4 u v*v^(5/4:ℝ)≤C

theorem polychromatic_four_at_each_start {D:ℝ→Set Site} {B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D)(N:ℕ):
    ∃K:ℝ,1≤K ∧ ∀(w:MixedWord 4)(t:ℕ),1≤t →
      weight critical w N t*(t:ℝ)^(5/4:ℝ)≤K := by
  let k:=padding B
  have k8:8≤k:=padding_ge_eight disks.error_nonneg
  have kp:0<k:=by linarith
  let u:=k*((N:ℝ)+1)
  have u1:1≤u:=by
    dsimp only [u]
    nlinarith only [k8,mul_nonneg kp.le (Nat.cast_nonneg N)]
  obtain ⟨C,VL⟩:=raw u u1
  obtain ⟨V,beyond⟩:=eventually_atTop.1 VL
  let T:=max 2 (max (2*k^2*((N:ℝ)+1)+2) (V*k+2))
  refine ⟨max 1 (max (C*(2*k)^(5/4:ℝ)) (T^(5/4:ℝ))),le_max_left _ _,?_⟩
  intro w t t1
  have tp:0<(t:ℝ):=by exact_mod_cast t1
  have bt:((t-1:ℕ):ℝ)=(t:ℝ)-1:=by rw [Nat.cast_sub t1,Nat.cast_one]
  by_cases large:T≤(t:ℝ)
  · have T2:2≤(t:ℝ):=(le_max_left _ _).trans large
    have Ts:=((le_max_left (2*k^2*((N:ℝ)+1)+2) (V*k+2)).trans (le_max_right 2 _)).trans large
    have Tv:=((le_max_right (2*k^2*((N:ℝ)+1)+2) (V*k+2)).trans (le_max_right 2 _)).trans large
    have wid:2*(padding B)^2*((N+1:ℕ):ℝ)≤((t-1:ℕ):ℝ):=by
      rw [bt,Nat.cast_add,Nat.cast_one];change 2*k^2*((N:ℝ)+1)≤(t:ℝ)-1;linarith
    have R:=beyond (((t-1:ℕ):ℝ)/k) (by rw [bt];apply (le_div_iff₀ kp).mpr;linarith only [Tv])
    let P:=PhysicalArm.weight D critical 4 u (((t-1:ℕ):ℝ)/k)
    have cmp:weight critical w N t≤P:=by
      simpa only [P,PhysicalArm.weight,weight,u,k,Nat.cast_add,Nat.cast_one] using
        (measureReal_mono (μ:=siteLaw critical) (relaxed_to_disk disks w (le_rfl : N+1≤N+1) wid) (measure_ne_top _ _))
    have O:(t:ℝ)/(2*k)≤((t-1:ℕ):ℝ)/k:=by
      rw [bt];apply (div_le_div_iff₀ (by positivity) kp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right T2 kp.le]
    have bd:P*((t:ℝ)/(2*k))^(5/4:ℝ)≤C:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) O (by norm_num)) (show 0≤P from measureReal_nonneg)).trans R
    exact (four_cost (by positivity : 0<2*k) tp bd cmp).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (mul_le_of_le_one_left (Real.rpow_nonneg tp.le _) (show weight critical w N t≤1 from measureReal_le_one)).trans
      ((Real.rpow_le_rpow tp.le (lt_of_not_ge large).le (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem qualify_four_constants {ε:ℝ}{j:ℕ}(each:∀w:MixedWord j,QualifiedWord ε w):
    ∃N:ℕ,∃G:ℝ,1≤N ∧ 1≤G ∧ ∀(w:MixedWord j)(s t:ℕ),N≤s→s+1<t→
      ∀p:Icc (0:ℝ) 1,NoEarlier ε p t→weight p w s t≤G*weight critical w s t:=by
  classical
  choose counts cost good using each
  let N:=1+∑w,counts w
  let G:ℝ:=1+∑w,|cost w|
  have N1:1≤N:=by dsimp only [N];omega
  have G1:1≤G:=by dsimp only [G];linarith only [Finset.sum_nonneg (s:=Finset.univ) (fun w _=>abs_nonneg (cost w))]
  refine ⟨N,G,N1,G1,?_⟩
  intro w s t ns st p h
  by_cases ref:p=critical
  · subst p;exact le_mul_of_one_le_left measureReal_nonneg G1
  have ns':counts w≤s:=by
    have le:counts w≤∑v,counts v:=Finset.single_le_sum (f:=counts) (fun _ _=>Nat.zero_le _) (Finset.mem_univ w)
    dsimp only [N] at ns;omega
  have upper:cost w≤G:=by
    have le:|cost w|≤∑v,|cost v|:=Finset.single_le_sum (f:=fun v=>|cost v|) (fun _ _=>abs_nonneg _) (Finset.mem_univ w)
    dsimp only [G];linarith only [le,le_abs_self (cost w)]
  exact (good w s t ns' st p ref ((noEarlier_iff_le_firstSquare ε p t).1 h)).trans
    (mul_le_mul_of_nonneg_right upper measureReal_nonneg)

theorem four_without_any_six {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D){ε:ℝ}(four:∀w:MixedWord 4,QualifiedWord ε w):
    ∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t→∀p:Icc (0:ℝ) 1,NoEarlier ε p t→∀x:Site,
       (siteLaw p).real {ω|Pivotal.FourBox ω x t}≤U*(t:ℝ)^(-(5/4:ℝ)):=by
  obtain ⟨N,G,N1,G1,word⟩:=qualify_four_constants four
  obtain ⟨K,_K1,F⟩:=polychromatic_four_at_each_start disks raw N
  have G0:=zero_le_one.trans G1
  let a:ℝ:=(N:ℝ)+1
  have a1:1≤a:=by dsimp only [a];linarith only [Nat.cast_nonneg (α:=ℝ) N]
  let d4:ℝ:=(Fintype.card (MixedWord 4):ℝ)
  let U:=max (a^(5/4:ℝ)) (d4*G*K)
  refine ⟨U,(Real.one_le_rpow a1 (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _),?_⟩
  intro t t1 p hp x
  have pt:0<(t:ℝ):=by exact_mod_cast t1
  by_cases large:N+1<t
  · have h(w:MixedWord 4):weight p w N t≤G*(K*(t:ℝ)^(-(5/4:ℝ))):=by
      apply (word w N t le_rfl large p hp).trans
      apply mul_le_mul_of_nonneg_left _ G0
      rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
      exact F w t t1
    have v:=sum_late_words p x (cropped_four N1 large x) h
    exact v.trans ((by ring : d4*(G*(K*(t:ℝ)^(-(5/4:ℝ))))=(d4*G*K)*(t:ℝ)^(-(5/4:ℝ))).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
    refine (mul_le_of_le_one_left (by positivity) measureReal_le_one).trans ?_
    apply (Real.rpow_le_rpow pt.le _ (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _)
    dsimp only [a];exact_mod_cast (show t≤N+1 by omega)

theorem guard_and_window_only_four {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D){ε:ℝ}(eps:ε<1/2)(four:∀w:MixedWord 4,QualifiedWord ε w)
    {a U:ℝ}(ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤U):
    ∃b:ℝ,0<b ∧ (∃K:ℝ,1≤K ∧ Clock.Window b K) ∧
      ∀(p:Icc (0:ℝ) 1)(t:ℕ),|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1):=by
  obtain ⟨K,K1,box⟩:=four_without_any_six disks raw four
  obtain ⟨M,C,M0,Cp,diff⟩:=square_russo_of_onearm_order ap one K K1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp diff box
  exact ⟨b,bp,⟨K,K1,fun t tp p small=>box t tp p ((good p t small).shrink le_rfl (Nat.le_succ _)) 0⟩,good⟩
#print axioms four_without_any_six
#print axioms guard_and_window_only_four
end KiwiLean.R404.Triangular.Nolin

/-! Classify the actual color words forced by the four real paths.
Up to cyclic order there are just two balanced four-arm words:
alternating or adjacent equal colors. No independence of arms.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm KiwiLean.R404.PolyClip
open scoped ENNReal Classical Topology BigOperators

theorem tracked_relaxed_of_bundle {j:ℕ} {ι:Type*} (e:Fin j≃ι) {ω:Config} {z:Site} {s t:ℕ}
    (lt:s+1<t) (C:ι→Set Site) (W:ColorArmBundle ι C z s t)
    (col:ι→Bool) (white:∃i,col i=true) (black:∃i,col i=false)
    (color:∀i,∀v∈C i, ω v=col i) :
    ∃w:MixedWord j, (∃f:Fin j≃ι,∀i,w.val i=col (f i)) ∧ shiftConfig z ω ∈ relaxedEvent w s t := by
  let I:={q:Site|siteRadius q≤s}
  let O:={q:Site|siteRadius q<t}
  let V (i:Fin j):={q:Site|z+q∈W.region (e i)}
  have eq(v:Site):siteRadius (-z+v)=latticeDist z v := by simp only [latticeDist,sub_eq_add_neg,add_comm (-z) v]
  have clip (i:Fin j):Crosses (G:=latticeWalkGraph) I O (V i) := by
    apply crop (a:=-z+W.source (e i)) (b:=-z+W.target (e i))
    · exact (eq _).trans_le (W.starts _)
    · change ¬siteRadius (-z+W.target (e i))<t
      rw [eq,W.ends];omega
    · exact fun _ h=>(show siteRadius _≤s from h).trans_lt (by omega)
    · intro a ha b edge
      change siteRadius b<t
      have := adjacent_siteRadius_le edge
      change siteRadius a≤s at ha
      omega
    · apply (W.walk (e i)).add_left (-z)
      intro q hq
      change z+(-z+q) ∈ W.region (e i)
      simpa only [add_neg_cancel_left] using hq
  choose x y inn out P simpP good using clip
  choose a aI ax using inn
  choose b bO yb using out
  have boundaries (i:Fin j) :
      (siteRadius (a i)=s ∧ adjacent (a i) (x i) ∧ siteRadius (x i)=s+1) ∧
      siteRadius (b i)=t ∧ adjacent (y i) (b i) ∧ siteRadius (y i)+1=t := by
    have hi:=good i (x i) (P i).start_mem_support
    have ho:=good i (y i) (P i).end_mem_support
    have al:siteRadius (a i)≤s := aI i
    have ol:¬siteRadius (b i)<t := bO i
    have xl:¬siteRadius (x i)≤s := hi.2.2
    have yl:siteRadius (y i)<t := ho.2.1
    have ei:=adjacent_siteRadius_le (ax i)
    have eo:=adjacent_siteRadius_le (yb i)
    exact ⟨⟨by omega,ax i,by omega⟩,by omega,yb i,by omega⟩
  let key(i:Fin j):=rimKey (2*s+1) (a i+x i)
  have mm(i:Fin j):siteRadius (a i+x i)=2*s+1 :=
    midpoint_layer (boundaries i).1.1 (boundaries i).1.2.2 (ax i)
  have ki : Injective key := by
    intro i k same
    have mids := rimKey_inj (2*s+1) (mm i) (mm k) same
    rcases midpoint_determines_edge (ax i) (ax k) mids with ⟨_,xx⟩|⟨bad,_⟩
    · by_contra ne
      have iS := (good i (x i) (P i).start_mem_support).1
      have kS := (good k (x k) (P k).start_mem_support).1
      exact Set.disjoint_left.mp (W.disjoint (e.injective.ne ne)) iS (xx.symm ▸ kS)
    · have h:siteRadius (a i)=siteRadius (x k):=congrArg siteRadius bad
      rw [(boundaries i).1.1,(boundaries k).1.2.2] at h;omega
  let orderPerm:=Tuple.sort key
  let w:Fin j→Bool:=fun i=>col (e (orderPerm i))
  have mixed (v:Bool) (h:∃i,col i=v):∃i,w i=v := by
    obtain ⟨i,hi⟩:=h
    exact ⟨orderPerm.symm (e.symm i),by simpa only [w,Equiv.apply_symm_apply] using hi⟩
  refine ⟨⟨w,mixed true white,mixed false black⟩,⟨orderPerm.trans e,fun _=>rfl⟩,⟨{
    rot:=Equiv.refl _
    cyclic:=⟨0,fun i=>by simp only [Equiv.refl_apply,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]⟩
    a:=a ∘ orderPerm, x:=x ∘ orderPerm,y:=y ∘ orderPerm,b:=b ∘ orderPerm
    first:=fun i=>(boundaries (orderPerm i)).1
    last:=fun i=>(boundaries (orderPerm i)).2
    order:=(Tuple.monotone_sort key).strictMono_of_injective (ki.comp orderPerm.injective)
    path:=fun i=>P (orderPerm i)
    simple:=fun i=>simpP (orderPerm i)
    disjoint:=?_,colored:=?_
    }⟩⟩
  · intro i k ne
    exact Set.disjoint_left.mpr fun q hi hk => Set.disjoint_left.mp
      (W.disjoint (e.injective.ne (orderPerm.injective.ne ne))) (good _ q hi).1 (good _ q hk).1
  · intro i q hq
    have g:=good (orderPerm i) q hq
    exact ⟨lt_of_not_ge g.2.2,g.2.1,color _ _ (W.colored _ g.1).1⟩


def checker : MixedWord 4:=⟨fun i=>decide (i.val%2=0),⟨0,rfl⟩,⟨1,rfl⟩⟩
def paired : MixedWord 4:=⟨fun i=>decide (i.val<2),⟨0,rfl⟩,⟨2,rfl⟩⟩

theorem balanced_four_necklace : ∀w:Fin 4→Bool,(∑i,if w i then (1:ℕ) else 0)=2 →
    ∃r:Fin 4,(∀i,w i=checker.val (i+r)) ∨ (∀i,w i=paired.val (i+r)):=by
  decide

theorem shift_four_word {v w:MixedWord 4}{s t:ℕ}{r:Fin 4}(he:∀i,v.val i=w.val (i+r)):
    relaxedEvent v s t⊆relaxedEvent w s t:=by
  rintro ω ⟨H⟩
  let rot:=H.rot.trans (Equiv.addRight r)
  refine ⟨⟨rot,?_,H.a,H.x,H.y,H.b,H.first,H.last,H.order,H.path,H.simple,H.disjoint,?_⟩⟩
  · obtain ⟨k,old⟩:=H.cyclic
    refine ⟨k+r.val,fun i=>?_⟩
    change ((H.rot i)+r).val=_
    rw [Fin.val_add,old];omega
  · intro i x mem
    have q:=H.colored i x mem
    exact ⟨q.1,q.2.1,q.2.2.trans (he _)⟩

theorem cyclic_four_weight (p:Icc (0:ℝ) 1){v w:MixedWord 4}(s t:ℕ){r:Fin 4}
    (he:∀i,v.val i=w.val (i+r)):weight p v s t=weight p w s t:=by
  have inv:∀i,w.val i=v.val (i+(-r)):=by
    intro i
    simpa only [add_assoc,neg_add_cancel,add_zero] using (he (i+(-r))).symm
  have equality:relaxedEvent v s t=relaxedEvent w s t:=Subset.antisymm (shift_four_word he) (shift_four_word inv)
  exact congrArg (siteLaw p).real equality

theorem two_patterns_of_four {N t:ℕ}(N1:1≤N)(gap:N+1<t)(z:Site):
    {ω|Pivotal.FourBox ω z t}⊆shiftConfig z ⁻¹' (relaxedEvent checker N t ∪ relaxedEvent paired N t):=by
  rintro ω ⟨W⟩
  let c:Fin 2⊕Fin 2→Bool:=Sum.elim (fun _=>true) (fun _=>false)
  let en:(Fin 2⊕Fin 2)≃Fin 4:=finSumFinEquiv
  let W':ColorArmBundle (Fin 2⊕Fin 2) (Pivotal.pivotalColors ω) z N t:=
    {W with starts:=fun i=>(show latticeDist z (W.source i)≤1 from W.starts i).trans N1}
  obtain ⟨w,⟨f,comp⟩,hit⟩:=tracked_relaxed_of_bundle en.symm gap (Pivotal.pivotalColors ω) W' c
    ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩ (by rintro (i|i) q h <;> exact h)
  have count:(∑i,if w.val i then (1:ℕ) else 0)=2:=by
    calc _=∑i:Fin 4,(if c (f i) then (1:ℕ) else 0):=Finset.sum_congr rfl (fun i _=>by rw [comp i])
         _=∑k:Fin 2⊕Fin 2,(if c k then (1:ℕ) else 0):=f.sum_comp (fun k : Fin 2⊕Fin 2 => if c k then (1:ℕ) else 0)
         _=2:=by decide
  obtain ⟨r,H|H⟩:=balanced_four_necklace w.val count
  · exact Or.inl (shift_four_word H hit)
  · exact Or.inr (shift_four_word H hit)

#print axioms balanced_four_necklace
#print axioms cyclic_four_weight
#print axioms two_patterns_of_four
end KiwiLean.R404.Triangular.Nolin

/-! The other side of the *same* literal first failed square length:
the real Russo/Fisher first-failure argument from critical arms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem lower_first_square_from_guard {ε b:ℝ}(bp:0<b)
    (guard:∀(p:Icc (0:ℝ) 1)(t:ℕ),|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1))
    (p:Icc (0:ℝ) 1)(pc:p≠critical)(some:∃j:ℕ,below ε p j):
    b^(4/3:ℝ)*|(p:ℝ)-(critical:ℝ)|^(-(4/3:ℝ))≤(crossingLength ε p:ℝ):=by
  let n:=crossingLength ε p
  let δ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun he=>pc (Subtype.ext he)))
  have bad:below ε p n:=by
    dsimp only [n];rw [crossingLength,dite_eq_left some];exact Nat.find_spec some
  have passedBound:b<δ*(n:ℝ)^(3/4:ℝ):=by
    by_contra! h
    exact (guard p n h n (Nat.lt_succ_self _)) bad
  have power:=Real.rpow_le_rpow bp.le passedBound.le (by norm_num:(0:ℝ)≤4/3)
  rw [Real.mul_rpow dp.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    ←Real.rpow_mul (Nat.cast_nonneg n),show (3/4:ℝ)*(4/3)=1 by norm_num,Real.rpow_one] at power
  change b^(4/3:ℝ)*δ^(-(4/3:ℝ))≤(n:ℝ)
  rw [Real.rpow_neg dp.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos dp _)]
  simpa only [mul_comm (n:ℝ)] using power

theorem critical_first_square_infinite {ε:ℝ}(lo:ε<1/2):firstSquareLength ε critical=⊤:=by
  have c:minority critical=critical:=by apply Subtype.ext;rw [minority_formula];norm_num [critical]
  have none:¬∃n,below ε critical n:=by
    rintro ⟨n,np,bad⟩
    rw [c,critical_square_crossing_half np] at bad
    exact (not_le_of_gt lo) bad
  rw [firstSquareLength,dite_eq_right none]

theorem first_square_is_attained {ε:ℝ}{p:Icc (0:ℝ) 1}(some:∃j:ℕ,below ε p j):
    firstSquareLength ε p=(crossingLength ε p:WithTop ℕ):=by
  simp only [firstSquareLength,crossingLength,dite_eq_left some]

#print axioms lower_first_square_from_guard
#print axioms critical_first_square_infinite
end KiwiLean.R404.Triangular.Nolin



/-! Full physical four-arm window using just the alternating and paired
balanced words at ordinary **subcritical** parameters, with their own
inner cutoffs and constants, real fair disk polychromatic upper order,
and two-sided fair single-arm order. No six-arm or Kesten prior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem opposite_subcritical_from_rotation {ε:ℝ}{w:MixedWord 4}{r:Fin 4}
    (rotate:∀i,(oppositeWord w).val i=w.val (i+r))(h:SubcriticalWord ε w):
    SubcriticalWord ε (oppositeWord w):=by
  obtain ⟨N,G,b⟩:=h
  refine ⟨N,G,?_⟩
  intro s t ns sep p pos low tL
  rw [cyclic_four_weight p s t rotate,cyclic_four_weight critical s t rotate]
  exact b s t ns sep p pos low tL

private theorem compare_pair {ε:ℝ}(hc:SubcriticalWord ε checker)(hp:SubcriticalWord ε paired):
    ∃N:ℕ,∃G:ℝ,1≤N ∧ 1≤G ∧ ∀(w:MixedWord 4), w=checker ∨ w=paired →
    ∀t:ℕ,N+1<t → ∀p:Icc (0:ℝ) 1,NoEarlier ε p t→weight p w N t≤G*weight critical w N t:=by
  have checkerRing:∀i:Fin 4,(oppositeWord checker).val i=checker.val (i+1):=by intro i;fin_cases i <;> rfl
  have pairedRing:∀i:Fin 4,(oppositeWord paired).val i=paired.val (i+2):=by intro i;fin_cases i <;> rfl
  obtain ⟨n,C,A⟩:=two_biases_from_one checker hc (opposite_subcritical_from_rotation checkerRing hc)
  obtain ⟨m,F,B⟩:=two_biases_from_one paired hp (opposite_subcritical_from_rotation pairedRing hp)
  let N:=max 1 (max n m)
  let G:=max 1 (max C F)
  have G1:1≤G:=le_max_left _ _
  refine ⟨N,G,le_max_left _ _,G1,?_⟩
  intro w which t sep p good
  by_cases eq:p=critical
  · subst p;exact le_mul_of_one_le_left measureReal_nonneg G1
  have valid: (t:WithTop ℕ)≤firstSquareLength ε p:=(noEarlier_iff_le_firstSquare ε p t).1 good
  rcases which with rfl|rfl
  · exact (A N t ((le_max_left _ _).trans (le_max_right _ _)) sep p eq valid).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) measureReal_nonneg)
  · exact (B N t ((le_max_right _ _).trans (le_max_right _ _)) sep p eq valid).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) measureReal_nonneg)

theorem conditional_four_from_two_necklaces {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D){ε:ℝ}(hc:SubcriticalWord ε checker)(hp:SubcriticalWord ε paired):
    ∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t→∀p:Icc (0:ℝ) 1,NoEarlier ε p t→∀x:Site,
       (siteLaw p).real {ω|Pivotal.FourBox ω x t}≤U*(t:ℝ)^(-(5/4:ℝ)):=by
  obtain ⟨N,G,N1,G1,compare⟩:=compare_pair hc hp
  obtain ⟨K,_K1,F⟩:=polychromatic_four_at_each_start disks raw N
  have G0:=zero_le_one.trans G1
  let a:ℝ:=(N:ℝ)+1
  have a1:1≤a:=by dsimp only [a];linarith only [Nat.cast_nonneg (α:=ℝ) N]
  let U:=max (a^(5/4:ℝ)) (2*G*K)
  refine ⟨U,(Real.one_le_rpow a1 (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _),?_⟩
  intro t t1 p good x
  have pt:0<(t:ℝ):=by exact_mod_cast t1
  by_cases large:N+1<t
  · have h(w:MixedWord 4)(which:w=checker ∨ w=paired):weight p w N t≤G*(K*(t:ℝ)^(-(5/4:ℝ))):=by
      apply (compare w which t large p good).trans
      apply mul_le_mul_of_nonneg_left _ G0
      rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
      exact F w t t1
    let A:=relaxedEvent checker N t
    let E:=relaxedEvent paired N t
    have q:(siteLaw p).real {ω|Pivotal.FourBox ω x t} ≤ (siteLaw p).real (A∪E):=by
      exact (measureReal_mono (μ:=siteLaw p) (two_patterns_of_four N1 large x) (measure_ne_top _ _)).trans_eq
        (PhysicalArm.prob_preimage p x ((relaxed_measurable checker N t).union (relaxed_measurable paired N t)))
    have total:=q.trans (measureReal_union_le A E)
    have h₁:=h checker (Or.inl rfl)
    have h₂:=h paired (Or.inr rfl)
    calc _≤weight p checker N t+weight p paired N t:=total
         _≤(2*G*K)*(t:ℝ)^(-(5/4:ℝ)):=by linarith only [h₁,h₂]
         _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · rw [Real.rpow_neg pt.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos pt _)]
    refine (mul_le_of_le_one_left (by positivity) measureReal_le_one).trans ?_
    apply (Real.rpow_le_rpow pt.le _ (by norm_num : (0:ℝ)≤5/4)).trans (le_max_left _ _)
    dsimp only [a];exact_mod_cast (show t≤N+1 by omega)

theorem four_window_from_two_subcritical_words {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:FixedFourOrder D){ε:ℝ}(eps:ε<1/2)(hc:SubcriticalWord ε checker)(hp:SubcriticalWord ε paired)
    {a U:ℝ}(ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤U):
    ∃b:ℝ,0<b ∧ (∃K:ℝ,1≤K ∧ Clock.Window b K) ∧
      ∀(p:Icc (0:ℝ) 1)(t:ℕ),|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b → NoEarlier ε p (t+1):=by
  obtain ⟨K,K1,box⟩:=conditional_four_from_two_necklaces disks raw hc hp
  obtain ⟨M,C,M0,Cp,diff⟩:=square_russo_of_onearm_order ap one K K1
  obtain ⟨b,bp,good⟩:=no_early_square_of_guarded_four eps M0 Cp diff box
  exact ⟨b,bp,⟨K,K1,fun t tp p small=>box t tp p ((good p t small).shrink le_rfl (Nat.le_succ _)) 0⟩,good⟩

#print axioms conditional_four_from_two_necklaces
#print axioms four_window_from_two_subcritical_words
end KiwiLean.R404.Triangular.Nolin