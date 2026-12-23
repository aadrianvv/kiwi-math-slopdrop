import KiwiLean.R404.Dec23DiscreteAnnulusClip
import KiwiLean.R404.Dec23PolychromaticScales
import KiwiLean.R404.TriangularPivotalScales
import KiwiLean.R404.TriangularShortcutAnnularTests
import KiwiLean.R404.TriangularArmTranslation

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
