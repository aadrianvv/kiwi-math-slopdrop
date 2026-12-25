import KiwiLean.R404.RingRoughPositiveSharp

/-! Compact physical tests use the same fixed finite unions of open
balls on every mesh. A finite cover converts those comparisons to
uniform comparisons for all buffered pairs of discrete site panels.
The support and the two ports are represented by entries 0, 1 and 2. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open GPSPlane.Cutoff.Moment RimRead
open scoped Topology

abbrev PathPanel := Fin 3 → Set Site

def physicalPanel (r N : ℝ) (T : Fin 3 → Set ℂ) : PathPanel :=
  fun i => {x | ∃ z ∈ T i, dist (center x/(N:ℂ)) z < r}

def panelPrice (ρ δ η N : ℝ) (b : Bool) (S : PathPanel) : ℝ :=
  Bridge.probe (Rim.rings (ρ*N) ⌊η*N⌋₊ {0})
    {ω | across (openSites (square ⌊δ*N⌋₊ b ω) ∩ S 0) (S 1) (S 2)}

theorem panel_price_mono (ρ δ η N : ℝ) (b : Bool) : Monotone (panelPrice ρ δ η N b) := by
  intro S T sub
  refine div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter Subset.rfl ?_))
    (Bridge.mass_nn _)
  rintro ω ⟨x,hx,y,hy,path⟩
  exact ⟨x,sub 1 hx,y,sub 2 hy,path.mono (inter_subset_inter Subset.rfl (sub 0))⟩

theorem panel_price_bounds (ρ δ η N : ℝ) (b : Bool) (S : PathPanel) :
    panelPrice ρ δ η N b S ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (Bridge.mass_nn _) (Bridge.mass_nn _),?_⟩
  rcases (Bridge.mass_nn (Rim.rings (ρ*N) ⌊η*N⌋₊ {0})).eq_or_lt with zero | pos
  · unfold panelPrice Bridge.probe
    rw [← zero,div_zero]
    exact zero_le_one
  exact (div_le_one pos).mpr (measureReal_mono inter_subset_left)

def inBox (B N : ℝ) (S : PathPanel) : Prop :=
  ∀ i, ∀ x ∈ S i, ‖center x/(N:ℂ)‖ ≤ B

def panelRoom (h N M : ℝ) (S T : PathPanel) : Prop :=
  ∀ i, ∀ x ∈ S i, ∀ y, dist (center y/(M:ℂ)) (center x/(N:ℂ)) < h → y ∈ T i

theorem physical_panel_squeeze {h r B : ℝ} (low : 2*r ≤ h)
    {A : Set ℂ} (cover : closedBall (0:ℂ) B ⊆ ⋃ x ∈ A, ball x r)
    {N M : ℝ} {S T : PathPanel} (bound : inBox B N S) (room : panelRoom h N M S T) :
    ∃ U : Fin 3 → Set A, S ≤ physicalPanel r N (fun i => Subtype.val '' U i) ∧
      physicalPanel r M (fun i => Subtype.val '' U i) ≤ T := by
  let U := fun i => {z : A | ∃ x ∈ S i, dist (center x/(N:ℂ)) z.val < r}
  refine ⟨U,?_,?_⟩
  · intro i x hx
    obtain ⟨z,hz,near⟩ := mem_iUnion₂.mp (cover (mem_closedBall_zero_iff.mpr (bound i x hx)))
    exact ⟨z,⟨⟨z,hz⟩,⟨x,hx,near⟩,rfl⟩,near⟩
  rintro i y ⟨_,⟨z,⟨x,hx,close⟩,rfl⟩,near⟩
  refine room i x hx y ((dist_triangle _ z.val _).trans_lt ?_)
  rw [dist_comm z.val]
  linarith only [close,near,low]

def FixedPanelPrices (ρ δ η ε r : ℝ) : Prop :=
  ∀ T : Fin 3 → Set ℂ, (∀ i, (T i).Finite) →
    ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
      panelPrice ρ (δ/2) η M true (physicalPanel r M T) ≤
        panelPrice ρ δ η N true (physicalPanel r N T) + ε ∧
      panelPrice ρ δ η N false (physicalPanel r N T) ≤
        panelPrice ρ (δ/2) η M false (physicalPanel r M T) + ε

theorem moving_panel_prices {ρ δ η ε r h : ℝ} (B : ℝ) (rp : 0 < r) (low : 2*r ≤ h)
    (test : FixedPanelPrices ρ δ η ε r) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ S T : PathPanel,
      (inBox B M T → panelRoom h M N T S →
        panelPrice ρ (δ/2) η M true T ≤ panelPrice ρ δ η N true S + ε) ∧
      (inBox B N S → panelRoom h N M S T →
        panelPrice ρ δ η N false S ≤ panelPrice ρ (δ/2) η M false T + ε) := by
  obtain ⟨A,_,fin,cover⟩ := (isCompact_closedBall (0:ℂ) B).finite_cover_balls rp
  let := fin.fintype
  have allU (U : Fin 3 → Set A) :=
    test (fun i => Subtype.val '' U i) (fun i => (toFinite _).image _)
  filter_upwards [Filter.eventually_all.mpr allU] with N pay
  filter_upwards [Filter.eventually_all.mpr pay] with M go
  intro S T
  constructor
  · intro bound room
    obtain ⟨U,a,b⟩ := physical_panel_squeeze low cover bound room
    exact (panel_price_mono _ _ _ _ _ a).trans
      ((go U).1.trans (add_le_add_left (panel_price_mono _ _ _ _ _ b) _))
  intro bound room
  obtain ⟨U,a,b⟩ := physical_panel_squeeze low cover bound room
  exact (panel_price_mono _ _ _ _ _ a).trans
    ((go U).2.trans (add_le_add_left (panel_price_mono _ _ _ _ _ b) _))

#print axioms moving_panel_prices
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
