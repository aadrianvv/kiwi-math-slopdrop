# R404: genuine nearcritical four- and six-arm tests on the physical lattice

A strict Lean 4.35.0 replay of the exact source below produced exit 0. No added axioms, proof placeholders or numerical guesses. Do not mark the ranked cluster-profile problem complete.

**What is proved.** The comparison for actual below-characteristic-length, cyclically prescribed color words in Nolin's axial rhombus, the critical Kesten length relation, and the critical Euclidean DGLZ polychromatic powers imply a true calibrated nearcritical width for both original target events: the translated four-box arm upper bound and the translated local six-arm bound at every bounded physical intensity. The innermost rhombus may be a single site, colors of boundary endpoints are not read and boundary sites may be shared. Arm order is read at the actual crossing midpoint on a half-integer rhombus; discrete edge midpoint uniqueness is proved.

**Explicit priors rather than Lean axioms.** The native theorems below are implications. Their mathematical inputs are [Nolin](https://arxiv.org/abs/0711.4948), arm events §2.1 / §4.1 and below-length Theorem 27, with the scalar characteristic-length estimate, and [Du–Gao–Li–Zhuang](https://arxiv.org/abs/2205.15901), (1.6), Lemma 2.6(3) and Remark 2.7. Neither SLE constants, nearcritical infinite-dimensional trajectory convergence nor the complete critical cluster-size law are established by this receipt. The source focuses on the DGLZ order-free P4/P6 events; their existence is not silently equated to an alternating four-arm event. The separate clock normalization requires the actual alternating single-hexagon law.

Original sources: 271980a2087fc1641c3ba2267d04f032d4a20111 (older disk clip and marked-scale packet); eb3af05302ff953ea0f802728e44430f8ce4e15e (cyclic words); 1f3f085c200d57d41eda9bca7edc95e5a9f6bf8d (true relaxed words); 67d792cea9abe2429e38bafe7ff93175ea8851e4 (critical transport); f8a904a8571fce36879eb4c308713659624b1029 (width); f0567a9471647acb23ecbf62e6aa5882028bc7cc (local six). The combined native input reuses original definitions so that unrelated cold modules need not be rebuilt. No placeholders replace those declarations.

## Exact strict replay
Native invocation: `lean -j1 -DwarningAsError=true --error=hasSorry --stdin`. SHA256 of exact input including final newline: `7fffe70fcc7da185f80d40214fc09f5751d5ec1362f9d1e73b3d81d255fadafa`.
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
'KiwiLean.R404.Triangular.Nolin.rimKey_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.word_of_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.critical_word_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.midpoint_determines_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.relaxed_of_bundle' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.relaxed_to_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.critical_four_words' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.critical_six_words' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.calibrated_subwindow' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.windows_from_two_papers' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R404.Triangular.Nolin.original_local_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
import Mathlib.Data.Fin.Tuple.Sort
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
/-! No direct comparison on an arbitrary Euclidean discretization is needed.
The window is deduced from the ordinary characteristic-length product and
the below-length comparison for Nolin's literal cyclic rhombus crossings.
The microscopic alternating four-arm probability in the product uses
inner radius ZERO (the central hexagon is uncolored). -/
noncomputable section
open Real Set Function Relation MeasureTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

def alternatingFour : MixedWord 4 := ⟨![true,false,true,false],⟨0,rfl⟩,⟨1,rfl⟩⟩

structure NearLength (L:Icc (0:ℝ) 1→ℕ) (u₀ a G:ℝ) : Prop where
  neighborhood:0<u₀
  cost:1≤G
  lower:0<a
  characteristic:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u₀ →
    3≤L p ∧ a≤|(p:ℝ)-(critical:ℝ)| *(L p:ℝ)^2*weight critical alternatingFour 0 (L p)
  compare:∀(j:ℕ),j=4 ∨ j=6 → ∀(w:MixedWord j)(s t:ℕ),1≤s → s+1<t →
    ∀p:Icc (0:ℝ) 1, p≠critical → |(p:ℝ)-(critical:ℝ)|≤u₀ → t≤L p →
    weight p w s t≤G*weight critical w s t

theorem calibrated_subwindow {L:Icc (0:ℝ) 1→ℕ} {u₀ a G K:ℝ}
    (raw:NearLength L u₀ a G) (K1:1≤K)
    (four:∀t:ℕ,1≤t→weight critical alternatingFour 0 t*(t:ℝ)^(5/4:ℝ)≤K) :
    ∃e:ℝ,0<e ∧ ∀(t:ℕ),1≤t → ∀p:Icc (0:ℝ) 1, p≠critical →
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      |(p:ℝ)-(critical:ℝ)|≤u₀ ∧ t≤L p := by
  let e:=min u₀ (a/(2*K))
  have Kp:=zero_lt_one.trans_le K1
  refine ⟨e,lt_min raw.neighborhood (div_pos raw.lower (by positivity)),?_⟩
  intro t t1 p ne small
  let u:=|(p:ℝ)-(critical:ℝ)|
  have u0:0≤u:=abs_nonneg _
  have small':u*(t:ℝ)^(3/4:ℝ)≤e:=small
  have t1':(1:ℝ)≤t:=by exact_mod_cast t1
  have nb:u≤u₀ := (le_mul_of_one_le_right u0 (Real.one_le_rpow t1' (by norm_num))).trans
    (small'.trans (min_le_left _ _))
  obtain ⟨Lp,law⟩:=raw.characteristic p ne nb
  refine ⟨nb,?_⟩
  have lp:0<(L p:ℝ):=by exact_mod_cast (show 0<L p by omega)
  have f:=four (L p) (by omega)
  have split:(L p:ℝ)^(5/4:ℝ)*(L p:ℝ)^(3/4:ℝ)=(L p:ℝ)^2:=by
    rw [←Real.rpow_add lp,show (5/4:ℝ)+3/4=2 by norm_num];norm_num
  have bound:a≤K*(u*(L p:ℝ)^(3/4:ℝ)) := by
    calc a ≤ u*(L p:ℝ)^2*weight critical alternatingFour 0 (L p) := law
         _ = (weight critical alternatingFour 0 (L p)*(L p:ℝ)^(5/4:ℝ))*(u*(L p:ℝ)^(3/4:ℝ)) := by rw [←split];ring
         _ ≤ _ := mul_le_mul_of_nonneg_right f (by positivity)
  by_contra ht
  have gap:(L p:ℝ)≤t:=by exact_mod_cast (lt_of_not_ge ht).le
  have chain:=bound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow lp.le gap (by norm_num : (0:ℝ)≤3/4)) u0) Kp.le)
  have upper: (u*(t:ℝ)^(3/4:ℝ))*(2*K)≤a :=
    (le_div_iff₀ (by positivity)).mp (small'.trans (min_le_right _ _))
  linarith only [chain,upper,raw.lower]

private theorem cover4 {t:ℕ} (st:1+1<t) :
    {ω|Pivotal.FourBox ω 0 t} ⊆ shiftConfig 0 ⁻¹' (⋃w:MixedWord 4,relaxedEvent w 1 t) := by
  rintro ω ⟨W⟩
  let c:Fin 2 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 2 ⊕ Fin 2≃Fin 4).symm st
    (Pivotal.pivotalColors ω) W c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

private theorem cover6 (z:Site) {s t:ℕ} (st:s+1<t) :
    {ω|AnnularShortcutSixArms ω z s t} ⊆ shiftConfig z ⁻¹' (⋃w:MixedWord 6,relaxedEvent w s t) := by
  rintro ω ⟨W⟩
  let c:Fin 4 ⊕ Fin 2 → Bool:=Sum.elim (fun _=>true) (fun _=>false)
  obtain ⟨w,hw⟩:=relaxed_of_bundle (finSumFinEquiv : Fin 4 ⊕ Fin 2≃Fin 6).symm st
    (fun i=>(SixArmColors ω i) ∩ {v|s≤latticeDist z v}) W c ⟨Sum.inl 0,rfl⟩ ⟨Sum.inr 0,rfl⟩
    (by rintro (i|i) q h <;> exact h.1)
  exact Set.mem_iUnion.mpr ⟨w,hw⟩

private theorem union_bound {j s t:ℕ} {A:Set Config} (p:Icc (0:ℝ) 1) (z:Site)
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

theorem windows_from_two_papers {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:DiskPowers D B C₄ C₆ β)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ a G:ℝ} (raw:NearLength L u₀ a G) :
    ∃e:ℝ,0<e ∧ (∃U:ℝ,1≤U ∧ ∀t:ℕ,1≤t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|Pivotal.FourBox ω 0 t}≤U*(t:ℝ)^(-(5/4:ℝ))) ∧
    (∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β)) := by
  obtain ⟨K,K1,F⟩:=critical_four_words disks powers
  obtain ⟨J,J0,S⟩:=critical_six_words disks powers
  obtain ⟨e,ep,usable⟩:=calibrated_subwindow raw K1 (F alternatingFour 0 · (by decide))
  have Gp:=zero_lt_one.trans_le raw.cost
  have comp {j s t:ℕ} (ok:j=4 ∨ j=6) (sp:1≤s) (wide:s+1<t) (w:MixedWord j)
      (p:Icc (0:ℝ) 1) (near:|(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e) :
      weight p w s t≤G*weight critical w s t := by
    by_cases pc:p=critical
    · subst p;exact le_mul_of_one_le_left measureReal_nonneg raw.cost
    obtain ⟨a1,a2⟩:=usable t (by omega) p pc near
    exact raw.compare j ok w s t sp wide p pc a1 a2
  classical
  let c₄:ℝ:=(Fintype.card (MixedWord 4):ℝ)
  let c₆:ℝ:=(Fintype.card (MixedWord 6):ℝ)
  refine ⟨e,ep,?_,?_⟩
  · let U:=max (2^(5/4:ℝ)) (c₄*G*K)
    refine ⟨U,(Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (by norm_num)).trans (le_max_left _ _),?_⟩
    intro t t1 p near
    have tp:0<(t:ℝ):=by exact_mod_cast t1
    by_cases wide:1+1<t
    · have h(w:MixedWord 4):weight p w 1 t≤G*(K*(t:ℝ)^(-(5/4:ℝ))) := by
        apply (comp (Or.inl rfl) (by decide) wide w p near).trans
        apply mul_le_mul_of_nonneg_left _ Gp.le
        rw [Real.rpow_neg tp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos tp _)]
        exact F w 1 t le_rfl t1
      have b:=union_bound p 0 (cover4 wide) h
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
        (comp (Or.inr rfl) s1 wide w p near).trans (mul_le_mul_of_nonneg_left (S w s t s1 st) Gp.le)
      have b:=union_bound p z (cover6 z wide) h
      exact b.trans ((by ring : c₆*(G*(J*((s:ℝ)/(t:ℝ))^(2+β)))=(c₆*G*J)*((s:ℝ)/(t:ℝ))^(2+β)).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · have low:(1:ℝ)≤2*((s:ℝ)/(t:ℝ)) := by
        rw [←mul_div_assoc,le_div_iff₀ tp,one_mul]; exact_mod_cast (show t≤2*s by omega)
      have main:=Real.one_le_rpow low ex
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (div_nonneg sp.le tp.le)] at main
      exact (measureReal_le_one.trans main).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

#print axioms calibrated_subwindow
#print axioms windows_from_two_papers
end KiwiLean.R404.Triangular.Nolin
end
/-! The two original target forms used by the Fisher and GPS assemblies.
No statement about a derivative or convergence is inserted as an axiom. -/
noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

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

theorem original_local_six {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:DiskPowers D B C₄ C₆ β)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ a G:ℝ} (raw:NearLength L u₀ a G) :
    ∀ Λ : ℝ, 0≤Λ → ∃ d C β' : ℝ, 0<d ∧ d≤1 ∧ 0≤C ∧ 0<β' ∧ ∀ᶠ R : ℝ in atTop,
      ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
      ∀ (z : Site) (s t : ℕ), 0<s → s<t → (t:ℝ)≤d*R →
        (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤C*((s:ℝ)/(t:ℝ))^(2+β') := by
  obtain ⟨e,ep,_four,C,c0,S⟩ := windows_from_two_papers disks powers raw
  intro Λ Λ0
  obtain ⟨d,dp,d1,de⟩ := choose_fraction ep Λ0
  refine ⟨d,C,β,dp,d1,c0,powers.beta_pos,?_⟩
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

#print axioms original_local_six
end KiwiLean.R404.Triangular.Nolin

```
