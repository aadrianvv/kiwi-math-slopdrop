import KiwiLean.R398.WiredWindowGeometry

/-! The black protecting circuit reads disjoint coordinates from every
white event: the white circuits read only their annuli. Harris is
used for the white intersections, independent product restriction
for the black circuit. -/

namespace KiwiLean.R398.Arm

open Set Real MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal
noncomputable section

def annularSites (r R : ℕ) : Set Site :=
  {x | r < latticeDist 0 x ∧ latticeDist 0 x ≤ R}

theorem finite_annularSites (r R : ℕ) : (annularSites r R).Finite :=
  (finite_boxAround 0 R).subset fun _ h => h.2

theorem openCircuit_annular_local (r R : ℕ) :
    SiteLocal (annularSites r R) (openCircuit r R) := by
  intro ω ν he
  have transfer {α β : Config} (h : ∀ s ∈ annularSites r R, α s = β s) :
      α ∈ openCircuit r R → β ∈ openCircuit r R := by
    rintro ⟨C,hC,hb⟩
    refine ⟨C,hC,fun x hx => ?_⟩
    obtain ⟨hlo,hhi,hopen⟩ := hb x hx
    exact ⟨hlo,hhi,(h x ⟨hlo,hhi⟩).symm.trans hopen⟩
  exact ⟨transfer he,transfer (fun x hx => (he x hx).symm)⟩

theorem extendedCrossing_upper (n : ℕ) : IsUpperSet (extendedCrossing n) := by
  rintro ω ν h ⟨x,y,hx,hy,w⟩
  refine ⟨x,y,hx,hy,w.mono ?_⟩
  rintro z ⟨h₁,h₂⟩
  refine ⟨?_,h₂⟩
  change ν z = true
  have hh := h z
  change ω z = true at h₁
  rw [h₁] at hh
  by_contra hn
  have hz := Bool.eq_false_of_not_eq_true hn
  rw [hz] at hh
  exact (by decide : ¬ true ≤ false) hh

theorem extendedCrossing_local (n : ℕ) : SiteLocal (extendedStrip n) (extendedCrossing n) := by
  intro ω ν same
  have he : openSites ω ∩ extendedStrip n = openSites ν ∩ extendedStrip n := by
    ext x
    exact ⟨fun h => ⟨(same x h.2).symm.trans h.1,h.2⟩,fun h => ⟨(same x h.2).trans h.1,h.2⟩⟩
  change (∃ x y : Site, x.1 = (25*n:ℕ) ∧ y.1 = (160600*n:ℕ) ∧
    Walk (openSites ω ∩ extendedStrip n) x y) ↔ _
  rw [he]
  rfl

theorem blackCircuit_local (r R : ℕ) : SiteLocal (boxAround 0 R) (blackCircuit r R) := by
  intro ω ν same
  exact openCircuit_local r R (ω := flipColors ω) (ν := flipColors ν)
    (fun x hx => congrArg Bool.not (same x hx))

theorem blackCircuit_measure (r R : ℕ) :
    (siteLaw critical).real (blackCircuit r R) = (siteLaw critical).real (openCircuit r R) := by
  have hm := (openCircuit_annular_local r R).measurableSet (finite_annularSites r R)
  have he : (siteLaw critical).map flipColors = siteLaw critical := criticalLaw_map_flip
  rw [blackCircuit,measureReal_def,measureReal_def,← Measure.map_apply measurable_flipColors hm,he]

private def whiteCoordinates (U : Set Site) (ℓ : ℝ) : Set Site :=
  let n := windowScale ℓ
  outsideLayer U (100*ℓ) ∪ (annularSites (9*(4*n)) (20*(4*n)) ∪
    (annularSites (400*(200*n)) (802*(200*n)) ∪ extendedStrip n))

private theorem whiteCoordinates_finite {U : Set Site} (dom : Domain U) (ℓ : ℝ) :
    (whiteCoordinates U ℓ).Finite :=
  (dom.1.subset fun _ h => h.1).union ((finite_annularSites _ _).union
    ((finite_annularSites _ _).union (extendedStrip_finite _)))

private theorem whiteCoordinates_local (U : Set Site) (ℓ : ℝ) :
    SiteLocal (whiteCoordinates U ℓ) (windowWhite U ℓ) := by
  have h : SiteLocal (outsideLayer U (100*ℓ)) (reach U (100*ℓ)) := by intro _ _ he; exact reach_local he
  exact h.inter ((openCircuit_annular_local _ _).inter
    ((openCircuit_annular_local _ _).inter (extendedCrossing_local _)))

private theorem white_black_disjoint (U : Set Site) {ℓ : ℝ} (hℓ : 200 ≤ ℓ) :
    Disjoint (whiteCoordinates U ℓ) (boxAround 0 (20*windowScale ℓ)) := by
  let n := windowScale ℓ
  have ⟨hn,hN,_⟩ := windowScale_bounds hℓ
  rw [Set.disjoint_left]
  intro x hw hb
  have hbox : siteRadius x ≤ 20*n := mem_boxAround_zero.mp hb
  rcases hw with (h | (h | (h | h)))
  · have hb' : (siteRadius x:ℝ) ≤ 20*(n:ℝ) := by exact_mod_cast hbox
    have hl := h.2
    exact (not_lt_of_ge (by linarith [euclideanRadius_le_lattice x] : euclideanRadius x ≤ 100*ℓ-1)) hl
  · have hf := h.1
    change 9*(4*n) < siteRadius (x-0) at hf
    rw [sub_zero] at hf
    omega
  · have hf := h.1
    change 400*(200*n) < siteRadius (x-0) at hf
    rw [sub_zero] at hf
    omega
  · have hl := h.1
    rw [boxAround_eq_prod,mem_prod] at hb
    have hu : x.1 ≤ (20*n:ℕ) := by simpa only [Prod.fst_zero,zero_add] using hb.1.2
    omega

/-- The extra ordinary RSW rectangle crossing needed to bound the
conditioned window from below. It has a fixed aspect ratio and reads no
coordinates of the black annulus. -/
structure WindowCrossRSW (q : ℝ) : Prop where
  pos : 0 < q
  across : ∀ n : ℕ, 1 ≤ n → q ≤ (siteLaw critical).real (extendedCrossing n)

private theorem prob_white_window {p q : ℝ} (hrs : AttachmentRSW p) (hwide : WindowCrossRSW q)
    {U : Set Site} (dom : Domain U) {ℓ : ℝ} (hℓ : 200 ≤ ℓ) :
    reachProb U ℓ*(p^2*q) ≤ (siteLaw critical).real (windowWhite U ℓ) := by
  let n := windowScale ℓ
  let μ := siteLaw critical
  let A := reach U (100*ℓ)
  let I := openCircuit (9*(4*n)) (20*(4*n))
  let O := openCircuit (400*(200*n)) (802*(200*n))
  let X := extendedCrossing n
  let LA := outsideLayer U (100*ℓ)
  let LI := annularSites (9*(4*n)) (20*(4*n))
  let LO := annularSites (400*(200*n)) (802*(200*n))
  let LX := extendedStrip n
  have hn := (windowScale_bounds hℓ).1
  have hI : p ≤ μ.real I := hrs.inner (4*n) (by omega)
  have hO : p ≤ μ.real O := hrs.outer (200*n) (by omega)
  have hX : q ≤ μ.real X := hwide.across n hn
  have eA : SiteLocal LA A := by intro _ _ he; exact reach_local he
  have eI : SiteLocal LI I := openCircuit_annular_local _ _
  have eO : SiteLocal LO O := openCircuit_annular_local _ _
  have eX : SiteLocal LX X := extendedCrossing_local _
  have fA : LA.Finite := dom.1.subset fun _ h => h.1
  have fI : LI.Finite := finite_annularSites _ _
  have fO : LO.Finite := finite_annularSites _ _
  have fX : LX.Finite := extendedStrip_finite _
  have uA : IsUpperSet A := reach_upper _ _
  have uI : IsUpperSet I := openCircuit_upper _ _
  have uO : IsUpperSet O := openCircuit_upper _ _
  have uX : IsUpperSet X := extendedCrossing_upper _
  have pOX : p*q ≤ μ.real (O∩X) :=
    (mul_le_mul hO hX hwide.pos.le measureReal_nonneg).trans (critical_harris fO fX uO uX eO eX)
  have pIOX : p^2*q ≤ μ.real (I∩(O∩X)) := by
    rw [show p^2*q = p*(p*q) by ring]
    exact (mul_le_mul hI pOX (mul_nonneg hrs.pos.le hwide.pos.le) measureReal_nonneg).trans
      (critical_harris fI (fO.union fX) uI (uO.inter uX) eI (eO.inter eX))
  exact (mul_le_mul_of_nonneg_left pIOX measureReal_nonneg).trans
    (critical_harris fA (fI.union (fO.union fX)) uA (uI.inter (uO.inter uX)) eA (eI.inter (eO.inter eX)))

private theorem prob_windowGood {p q : ℝ} (hrs : AttachmentRSW p) (hwide : WindowCrossRSW q)
    {U : Set Site} (dom : Domain U) {ℓ : ℝ} (hℓ : 200 ≤ ℓ) :
    reachProb U ℓ*(p^3*q) ≤ (siteLaw critical).real (windowGood U ℓ) := by
  let n := windowScale ℓ
  let μ := siteLaw critical
  have hn := (windowScale_bounds hℓ).1
  have hb : p ≤ μ.real (windowBlack ℓ) := by
    unfold windowBlack
    rw [blackCircuit_measure]
    exact hrs.inner n hn
  have heW := whiteCoordinates_local U ℓ
  have heB : SiteLocal (boxAround 0 (20*n)) (windowBlack ℓ) := blackCircuit_local _ _
  have hh := local_independent (E := windowWhite U ℓ) (F := windowBlack ℓ) (whiteCoordinates_finite dom ℓ) (finite_boxAround 0 (20*n))
    (white_black_disjoint U hℓ) (fun ω ν h => heW (ω := ω) (ν := ν) h) (fun ω ν h => heB (ω := ω) (ν := ν) h)
  have hm : μ.real (windowGood U ℓ) = μ.real (windowWhite U ℓ)*μ.real (windowBlack ℓ) := by
    unfold windowGood
    simp only [measureReal_def,← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hh
  rw [hm,show reachProb U ℓ*(p^3*q) = (reachProb U ℓ*(p^2*q))*p by ring]
  exact mul_le_mul (prob_white_window hrs hwide dom hℓ) hb hrs.pos.le measureReal_nonneg

def windowMassFloor (p q : ℝ) : ℝ := ((1/200:ℝ)^2*(1/10:ℝ)^6)*(p^3*q)

theorem windowMassFloor_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < windowMassFloor p q := by unfold windowMassFloor; positivity

theorem condSmooth_window_lower {p q : ℝ} (hrs : AttachmentRSW p) (hwide : WindowCrossRSW q)
    {U : Set Site} (dom : Domain U) {ℓ : ℝ} (hℓ : 200 ≤ ℓ) (hu : disk (1604*ℓ) ⊆ U) :
    windowMassFloor p q ≤ condSmooth Transform.window U ℓ := by
  let C := (1/200:ℝ)^2*(1/10:ℝ)^6
  let μ := siteLaw critical
  let G := windowGood U ℓ
  have hC : 0 ≤ C := by positivity
  have mG : MeasurableSet G :=
    ((whiteCoordinates_local U ℓ).inter (blackCircuit_local (9*windowScale ℓ) (20*windowScale ℓ))).measurableSet
      ((whiteCoordinates_finite dom ℓ).union (finite_boxAround 0 _))
  have hi : ∫ ω, indicator G (fun _ => C) ω ∂μ = C*μ.real G := by
    rw [integral_indicator mG, setIntegral_const]
    simp only [measureReal_def,smul_eq_mul,mul_comm]
  have hg (ω : Config) : indicator G (fun _ => C) ω ≤ sample Transform.window ℓ U ω := by
    by_cases h : ω ∈ G
    · rw [indicator_of_mem h]
      exact windowGood_lower dom hℓ hu h
    · rw [indicator_of_notMem h]
      exact (Transform.window_valid.sample_bounds ℓ U ω).1
  have hm : C*μ.real G ≤ smooth Transform.window ℓ U := by
    rw [← hi]
    exact integral_mono ((integrable_const C).indicator mG)
      (Transform.window_valid.integrable ℓ dom.1 μ) hg
  rw [condSmooth,le_div_iff₀ (reachProb_pos dom (by linarith : 1 ≤ ℓ))]
  calc
    _ = C*(reachProb U ℓ*(p^3*q)) := by unfold windowMassFloor C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (prob_windowGood hrs hwide dom hℓ) hC
    _ ≤ _ := hm

end
end KiwiLean.R398.Arm
