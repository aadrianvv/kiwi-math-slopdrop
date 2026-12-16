import KiwiLean.R404.TriangularReservoirScale
import KiwiLean.R404.TriangularHiddenMasks

/-! R404: two ordinary arms can be cut at disjoint deterministic
integer boxes. Their short finite tests then have exactly product
probability under the actual triangular Bernoulli site law. -/

noncomputable section

open Set Relation MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem latticeDist_self (x : Site) : latticeDist x x = 0 := by
  simp only [latticeDist, sub_self, siteRadius_zero]

theorem latticeDist_pos_of_ne {x y : Site} (h : x ≠ y) : 0 < latticeDist x y := by
  by_contra hn
  have he : latticeDist x y = 0 := by omega
  change max (y.1-x.1).natAbs (y.2-x.2).natAbs = 0 at he
  have hh := max_le_iff.mp he.le
  have h₁ := hh.1
  have h₂ := hh.2
  exact h (Prod.ext (by omega) (by omega))

/-- Translate the first-hit argument to the start of any open walk. -/
theorem Walk.prefix_latticeDist {U : Set Site} {x y : Site} (h : Walk U x y)
    {r : ℕ} (hr : 0 < r) :
    (latticeDist x y < r ∧ Walk (U ∩ {z | latticeDist x z < r}) x y) ∨
      ∃ z, latticeDist x z = r ∧ Walk (U ∩ boxAround x r) x z := by
  obtain ⟨hx,hw⟩ := h
  induction hw with
  | refl =>
    have hlt : latticeDist x x < r := latticeDist_self x ▸ hr
    exact Or.inl ⟨hlt,Walk.refl ⟨hx,hlt⟩⟩
  | @tail y z _ he ih =>
    rcases ih with ⟨hy,hprev⟩ | hearlier
    · by_cases hz : latticeDist x z < r
      · exact Or.inl ⟨hz,hprev.tail he.1 ⟨he.2,hz⟩⟩
      · have hb := latticeDist_triangle x y z
        have hstep := adjacent_latticeDist_le_one he.1
        have hzr : latticeDist x z = r := by omega
        have hu : Walk (U ∩ boxAround x r) x y := hprev.mono (by
          intro v hv
          exact ⟨hv.1,Nat.le_of_lt hv.2⟩)
        exact Or.inr ⟨z,hzr,hu.tail he.1 ⟨he.2,hzr.le⟩⟩
    · exact Or.inr hearlier

theorem fullPlaneArm_iff_localized {ω : Config} {x : Site} {L : ℕ} :
    ω ∈ fullPlaneArm x L ↔
      ∃ y, latticeDist x y = L ∧ Walk (openSites ω ∩ boxAround x L) x y := by
  constructor
  · intro h
    obtain ⟨y,hy,hw⟩ := h
    by_cases hL : L = 0
    · refine ⟨x,by rw [hL,latticeDist_self],Walk.refl ⟨hw.1,?_⟩⟩
      change latticeDist x x ≤ L
      simp only [latticeDist_self, Nat.zero_le]
    · rcases hw.prefix_latticeDist (Nat.pos_of_ne_zero hL) with hshort | hhit
      · exact (not_lt_of_ge hy hshort.1).elim
      · exact hhit
  · rintro ⟨y,hy,hw⟩
    exact ⟨y,hy.ge,hw.mono inter_subset_left⟩

def boxBitOpen (x : Site) (r : ℕ) (bits : boxAround x r → Bool) : Set Site :=
  {z | ∃ hz : z ∈ boxAround x r, bits ⟨z,hz⟩ = true}

def localBoxArm (x : Site) (r : ℕ) : Set (boxAround x r → Bool) :=
  {bits | ∃ y, latticeDist x y = r ∧ Walk (boxBitOpen x r bits) x y}

theorem measurableSet_localBoxArm (x : Site) (r : ℕ) : MeasurableSet (localBoxArm x r) := by
  let _ : Finite (boxAround x r) := (finite_boxAround x r).to_subtype
  exact (Set.to_countable _).measurableSet

theorem fullPlaneArm_eq_preimage_box (x : Site) (r : ℕ) :
    fullPlaneArm x r = (fun ω : Config => fun z : boxAround x r => ω z.val) ⁻¹' localBoxArm x r := by
  ext ω
  rw [fullPlaneArm_iff_localized]
  have he : boxBitOpen x r (fun z => ω z.val) = openSites ω ∩ boxAround x r := by
    ext z
    constructor
    · rintro ⟨hz,hopen⟩
      exact ⟨hopen,hz⟩
    · rintro ⟨hopen,hz⟩
      exact ⟨hz,hopen⟩
  change _ ↔ ∃ y, latticeDist x y = r ∧ Walk (boxBitOpen x r (fun z => ω z.val)) x y
  rw [he]

theorem boxAround_disjoint_of_radius_lt {x y : Site} {r : ℕ}
    (h : 2*r < latticeDist x y) : Disjoint (boxAround x r) (boxAround y r) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  have he := latticeDist_triangle x z y
  rw [latticeDist_comm z y] at he
  change latticeDist x z ≤ r at hx
  change latticeDist y z ≤ r at hy
  omega

theorem fullPlaneArm_inter_eq_product (p : Set.Icc (0 : ℝ) 1) {x y : Site} {L : ℕ}
    (h : 2*L < latticeDist x y) :
    (siteLaw p).real (fullPlaneArm x L ∩ fullPlaneArm y L) =
      (siteLaw p).real (fullPlaneArm x L) * (siteLaw p).real (fullPlaneArm y L) := by
  have hindep := iIndepFun.indepFun_set (boxAround x L) (boxAround y L)
    (boxAround_disjoint_of_radius_lt h) (independent_site_bits p) (fun z => measurable_pi_apply z)
  rw [fullPlaneArm_eq_preimage_box, fullPlaneArm_eq_preimage_box (x := y)]
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  exact hindep.meas_inter ⟨_,measurableSet_localBoxArm x L,rfl⟩ ⟨_,measurableSet_localBoxArm y L,rfl⟩

/-- Two long arms give two independent short tests. In FISHER (5) take
the shortened radius to be floor of one fourth of the separation. -/
theorem fullPlaneArm_inter_le_product (p : Set.Icc (0 : ℝ) 1) {x y : Site} {R L : ℕ}
    (hL : L ≤ R) (h : 2*L < latticeDist x y) :
    (siteLaw p).real (fullPlaneArm x R ∩ fullPlaneArm y R) ≤
      (siteLaw p).real (fullPlaneArm x L) * (siteLaw p).real (fullPlaneArm y L) := by
  rw [← fullPlaneArm_inter_eq_product p h]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨⟨u,hu,hwu⟩,⟨v,hv,hwv⟩⟩
  exact ⟨⟨u,hL.trans hu,hwu⟩,⟨v,hL.trans hv,hwv⟩⟩

theorem fullPlaneArm_inter_le_quarter_product (p : Set.Icc (0 : ℝ) 1) {x y : Site}
    (hxy : x ≠ y) {R : ℕ} (hR : latticeDist x y / 4 ≤ R) :
    (siteLaw p).real (fullPlaneArm x R ∩ fullPlaneArm y R) ≤
      (siteLaw p).real (fullPlaneArm x (latticeDist x y / 4)) *
        (siteLaw p).real (fullPlaneArm y (latticeDist x y / 4)) := by
  have h := latticeDist_pos_of_ne hxy
  exact fullPlaneArm_inter_le_product p hR (by omega)

#print axioms fullPlaneArm_iff_localized
#print axioms fullPlaneArm_inter_eq_product
#print axioms fullPlaneArm_inter_le_quarter_product

end KiwiLean.R404.Triangular
