# R404 · physical four-arm and six-arm comparison

**Status: strictly checked partial components, not the full ranked Stauffer theorem.** Every box test is taken on the original triangular Bernoulli lattice. For any hexagonal-cell disk masks whose rims stay within B of the target circle, disjoint paths from integer box radius s to t contain disjoint *simple* paths in an annulus with radii k·s and t/k (k=8(B+1)), each touching the appropriate inner and outer boundary edges. This is path cropping, not an assumption of alternating order or a probabilistic color-switching argument. It holds at every center and every p. When aspect ratios are bounded, probability ≤1 gives the missing comparison constant.

The published critical event P_j is the existence of j disjoint crossings **not all the same color** [Du–Gao–Li–Zhuang, §2.4 (2.3), (1.6), Remark 2.7](https://arxiv.org/abs/2205.15901). The fixed-inner four-arm upper and variable-inner six-arm upper, together with a small-mesh nearcritical comparison of the same physical events (the relevant prior is [Nolin](https://arxiv.org/abs/0711.4948)), imply the precise original four-box window and six-arm window. **Those prior probabilistic estimates are inputs**, not Lean axioms or proved outputs here. Sharp asymptotics for *alternating* disk arms in DGLZ's Theorem 1.3, the physical square/disk shape calibration, and the actual GPS process limit remain separate. The definite article does not turn a literature citation into a kernel proof.

## Exact audit

Lean 4.35.0, single-core: `lean -j1 -DwarningAsError=true --error=hasSorry --stdin`. Fresh, unmodified native declared proofs from the repository; for this replay the listed exact prerequisite declarations are copied verbatim into one Lean source, other than removal of their original import headers, and helpers already checked on native dependencies. No synthetic signatures, axioms, stubs, or sorries. Input SHA-256 `0f881886dbf3f7565d29cac50805c770212a22d6068b6ea6760d12ef754c26ea`, exit 0. Output from the live check:

```text
'KiwiLean.R404.PolyClip.crop' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.PolyClip.bundle_crop' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.PolyClip.safe_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.PolyClip.four_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.PolyClip.six_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PhysicalArm.crop_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PhysicalArm.four_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PhysicalArm.six_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PhysicalArm.four_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PhysicalArm.six_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.PhysicalArm.local_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Native full-module locations: `formalization/KiwiLean/R404/{Dec23DiscreteAnnulusClip,Dec23PolychromaticScales,Dec23PhysicalPolychromatic,Dec23PhysicalArmWindows}.lean`, fixed at commit `8d0e1d4d67e3708b1fb5082c62215c7e02aa65be`. Base inputs: `KiwiLean.R404.TriangularReservoirScale`, `KiwiLean.R398.ArmDomain` and Mathlib. For reproducibility the **literal fully typed, checked input** is reproduced below, so neither the deep original dependency tree nor external percolation libraries need to be reconstructed before testing the relative geometry. It elaborates from original base oleans and no additional mathematical assumptions except those explicitly visible in each statement.

The pristine original prerequisite fragments used below are (each range includes the named starting declaration up to but not including its ending declaration):

```text
KiwiLean/R404/TriangularSingleEdgeContact | theorem adjacent_ne ... (excluding theorem adjacent_latticeDist_eq_one)
KiwiLean/R398/CrosscutWalkScan | abbrev latticeWalkGraph ... (excluding namespace LatticeWalkGraph)
KiwiLean/R404/TriangularShortcutSixArms | structure ColorArmBundle ... (excluding def HasShortcutSixArms)
KiwiLean/R404/TriangularPivotalArmEvents | def pivotalColors ... (excluding def ThreeAnnulus)
KiwiLean/R404/TriangularShortcutAnnularTests | def AnnularShortcutSixArms ... (excluding private theorem walk_suffix_from_inner_layer)
KiwiLean/R404/TriangularPivotalScales | theorem euclideanRadius_le_two_siteRadius ... (excluding theorem euclideanRadius_latticeDist_le)
KiwiLean/R404/TriangularArmTranslation | def shiftConfig ... (excluding theorem fullPlaneArm_eq_preimage_shift)
KiwiLean/R404/TriangularFreshTrialProbability | def readColors ... (excluding theorem measurePreserving_readColors)
KiwiLean/R404/TriangularCylinderHarris | def ReadsColors ... (excluding theorem ReadsColors.mono)
KiwiLean/R404/TriangularCylinderHarris | private def extendColors ... (excluding private theorem extendColors_colorBelow)
KiwiLean/R404/TriangularCylinderHarris | private theorem ReadsColors.eq_preimage ... (excluding theorem siteLaw_finite_harris)
```

```lean
import KiwiLean.R404.TriangularReservoirScale
import KiwiLean.R398.ArmDomain
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic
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
open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace KiwiLean.R404.Triangular
theorem adjacent_ne {x y : Site} (h : adjacent x y) : x ≠ y := by
  intro he
  subst y
  simp [adjacent] at h


abbrev latticeWalkGraph : SimpleGraph Site where
  Adj := adjacent
  symm := ⟨fun _ _ h => adjacent_symm h⟩
  loopless := ⟨fun _ h => adjacent_ne h rfl⟩


structure ColorArmBundle (ι : Type*) (colors : ι → Set Site) (c : Site) (r t : ℕ) where
  region : ι → Set Site
  source : ι → Site
  target : ι → Site
  disjoint : Pairwise (Disjoint on region)
  colored : ∀ i, region i ⊆ colors i ∩ boxAround c t
  starts : ∀ i, source i ∈ boxAround c r
  ends : ∀ i, latticeDist c (target i) = t
  walk : ∀ i, Walk (region i) (source i) (target i)

abbrev SixArmColors (ω : Config) : Fin 4 ⊕ Fin 2 → Set Site :=
  Sum.elim (fun _ => openSites ω) (fun _ => {x | ω x = false})


namespace Pivotal
def pivotalColors {ι : Type*} (ω : Config) : ι ⊕ Fin 2 → Set Site :=
  Sum.elim (fun _ => openSites ω) (fun _ => {q | ω q=false})

def FourBox (ω : Config) (x : Site) (t : ℕ) : Prop :=
  Nonempty (ColorArmBundle (Fin 2 ⊕ Fin 2) (pivotalColors ω) x 1 t)


end Pivotal

def AnnularShortcutSixArms (ω : Config) (c : Site) (r t : ℕ) : Prop :=
  Nonempty (ColorArmBundle (Fin 4 ⊕ Fin 2)
    (fun i => (SixArmColors ω i) ∩ {z | r ≤ latticeDist c z}) c r t)


theorem euclideanRadius_le_two_siteRadius (s : Site) :
    euclideanRadius s≤2*(siteRadius s:ℝ) := by
  let a : ℝ := s.1
  let b : ℝ := s.2
  let D : ℝ := siteRadius s
  have nc (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using
      congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs n)
  have bd₀ : |a|≤D := by
    change |(s.1:ℝ)| ≤ ((max s.1.natAbs s.2.natAbs : ℕ):ℝ)
    rw [← nc]
    exact_mod_cast (le_max_left s.1.natAbs s.2.natAbs)
  have bd₁ : |b|≤D := by
    change |(s.2:ℝ)| ≤ ((max s.1.natAbs s.2.natAbs : ℕ):ℝ)
    rw [← nc]
    exact_mod_cast (le_max_right s.1.natAbs s.2.natAbs)
  have d0 : 0≤D := (abs_nonneg a).trans bd₀
  have s₀ : a^2≤D^2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) bd₀ _
  have s₁ : b^2≤D^2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) bd₁ _
  have cross : a*b≤D*D := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul bd₀ bd₁ (abs_nonneg _) d0)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have eq : euclideanRadius s^2 = a^2+a*b+b^2 := euclideanRadius_sq s
  change euclideanRadius s^2≤(2*D)^2
  nlinarith only [eq,s₀,s₁,cross,sq_nonneg D]


def shiftConfig (z : Site) (ω : Config) : Config := fun x => ω (z+x)

theorem measurePreserving_shiftConfig (p : Set.Icc (0 : ℝ) 1) (z : Site) :
    MeasurePreserving (shiftConfig z) (siteLaw p) (siteLaw p) := by
  refine ⟨Measurable.of_eval fun x => measurable_pi_apply (z+x),?_⟩
  let e := (Equiv.addLeft z).symm
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e : Config → Config) =
      shiftConfig z := by
    funext ω x
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site => Bool) e ω (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h
  rw [← he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : Site => bernoulliMeasure true false p) e

theorem adjacent_add_left_iff (z x y : Site) : adjacent (z+x) (z+y) ↔ adjacent x y := by
  have h₁ : (z.1+y.1)-(z.1+x.1) = y.1-x.1 := by ring
  have h₂ : (z.2+y.2)-(z.2+x.2) = y.2-x.2 := by ring
  have h₃ : (z.1+y.1)+(z.2+y.2) = (z.1+x.1)+(z.2+x.2) ↔
      y.1+y.2 = x.1+x.2 := by omega
  change ((|(z.1+y.1)-(z.1+x.1)| = 1 ∧ z.2+y.2 = z.2+x.2) ∨
    (z.1+y.1 = z.1+x.1 ∧ |(z.2+y.2)-(z.2+x.2)| = 1) ∨
    ((z.1+y.1)+(z.2+y.2) = (z.1+x.1)+(z.2+x.2) ∧ |(z.1+y.1)-(z.1+x.1)| = 1)) ↔ adjacent x y
  simp only [h₁,h₂,h₃,add_left_cancel_iff,adjacent]

theorem latticeDist_add_left (z x y : Site) : latticeDist (z+x) (z+y) = latticeDist x y :=
  congrArg siteRadius (by abel : (z+y)-(z+x) = y-x)

theorem Walk.add_left {U V : Set Site} {x y : Site} (h : Walk U x y) (z : Site)
    (hUV : ∀ u ∈ U, z+u ∈ V) : Walk V (z+x) (z+y) := by
  refine ⟨hUV x h.1,?_⟩
  exact ReflTransGen.lift (fun u => z+u)
    (fun a b he => ⟨(adjacent_add_left_iff z a b).mpr he.1,hUV b he.2⟩) x y h.2


def readColors (S : Set Site) (ω : Config) : S → Bool := fun x => ω x.val


def ReadsColors (S : Set Site) (E : Set Config) : Prop :=
  ∀ ⦃ω ω' : Config⦄, Set.EqOn ω ω' S → (ω ∈ E ↔ ω' ∈ E)


private def extendColors (S : Set Site) (a : S → Bool) : Config :=
  fun x => if h : x ∈ S then a ⟨x,h⟩ else false


private theorem ReadsColors.eq_preimage {S : Set Site} {E : Set Config} (h : ReadsColors S E) :
    E = readColors S ⁻¹' (extendColors S ⁻¹' E) := by
  ext ω
  exact h (show Set.EqOn ω (extendColors S (readColors S ω)) S from fun x hx => by
    simp [extendColors,readColors,hx])

theorem ReadsColors.measurableSet {S : Set Site} {E : Set Config} (h : ReadsColors S E)
    (hS : S.Finite) : MeasurableSet E := by
  let _ : Finite S := hS.to_subtype
  rw [h.eq_preimage]
  exact (Set.to_countable _).measurableSet.preimage
    (Measurable.of_eval (fun x => measurable_pi_apply x.val))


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
```

## Global source-only join (not a kernel receipt)

```lean
import KiwiLean.R404.Dec23NativePriorReduction
import KiwiLean.R404.Dec23PhysicalArmWindows

/-! Native prior reduction sharing the same calibrated GPS state. The two
box/raw-order comparisons are no longer premises: the actual P4 and P6
box tests are consequences of the standard physical domain priors. No
small-mesh Gaussian/GPS trajectory assumption is silently fabricated. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal Topology ContDiff
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

theorem ranked_profile_from_physical_annuli {State:Type*}
    [PseudoMetricSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    {D:ShortcutQuadTopology State} (E:ShortcutCompactQuadStateEncoding D) (law:ℝ→ProbabilityMeasure State)
    (gps:GPSWeakStateLimitInput E law Clock.fourArm)
    (arc:ShortcutArcStraightening PhysicalPlane) (tails:OffCriticalCrossingDecay)
    {c η:ℝ} (hc:0<c) (hη:0<η) (one:DiskPrefactor c η)
    {T Masks:ℝ→Set Site} {C d B C₄ C₆ β e A s K κ:ℝ} {Q N:Clock.OuterTest}
    (four:Clock.DiskInput T C d) (faces:Clock.ShapeInput Q N s K κ)
    (disks : PhysicalArm.DiskMasks Masks B) (powers : PhysicalArm.CriticalPowers Masks B C₄ C₆ β)
    (compare : PhysicalArm.SmallMeshComparison Masks e A) : RankedStaufferProfile := by
  obtain ⟨K',K1,H⟩ := PhysicalArm.four_window disks powers compare
  have win : Clock.Window e K' := H
  have six : LocalSixArmWindow := PhysicalArm.local_six disks powers compare
  have ep := compare.width
  obtain ⟨clock,_hc4,limit⟩:=Clock.normalized_clock four faces
  have macros:=common_macro_disk_laws_from_GPS E law Clock.fourArm gps limit arc six hc hη one ep K1 win
  obtain ⟨joint,ref,rect,positive⟩:=profile_suppliers_from_small_four_window hc hη one ep K1 win macros tails
  exact nearCritical_profile_with_derived_critical_tail joint ref rect positive


#print axioms ranked_profile_from_physical_annuli
end KiwiLean.R404.Triangular
```
