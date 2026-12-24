import KiwiLean.R404.PivotalReverse

/-! # Exact pivotal price at any of the four marked corners

Reflection lets either endpoint of the source arc serve as the tip,
and interchange of the two arcs supplies the other two choices.
No change to the contacts of a marked arc is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory ProbabilityTheory Set Filter KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
open scoped Topology ComplexConjugate

def mirrored (ω : Config) : Config := fun x => ω (mirror x)

theorem mirror_law :
    MeasurePreserving mirrored (siteLaw critical) (siteLaw critical) := by
  let e : Site ≃ Site := ⟨mirror,mirror,mirror_twice,mirror_twice⟩
  refine ⟨Measurable.of_eval (fun x => measurable_pi_apply (mirror x)),?_⟩
  have heF : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e) : Config → Config) =
      mirrored := by
    funext ω x
    have he : e (mirror x) = x := mirror_twice x
    exact (congrArg (MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e ω) he).symm.trans
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site => Bool) e ω (mirror x))
  rw [← heF]
  exact Measure.infinitePi_map_piCongrLeft
    (μ := fun _ : Site => bernoulliMeasure true false critical) e

private theorem flip_other {ι : Type} {x y : ι} (h : x ≠ y) (a : ι → Bool) :
    flipAt y a x = a x := by
  classical
  exact Function.update_of_ne h _ _

theorem flip_mirrored (ω : Config) : flipAt 0 (mirrored ω) = mirrored (flipAt 0 ω) := by
  funext x
  by_cases eq : x = 0
  · subst x
    simp [mirrored,flipAt]
  have ne : mirror x ≠ 0 := fun h => eq (mirror_bij.1 (h.trans mirror_zero.symm))
  rw [flip_other eq]
  exact (flip_other ne ω).symm

theorem mirror_cross {Q R : Quad} (same : R.sites = reflected Q.sites)
    (start : ∀ i, mirror i ∈ R.source ↔ i ∈ Q.source)
    (finish : ∀ i, mirror i ∈ R.target ↔ i ∈ Q.target) (ω : Config) :
    mirrored ω ∈ R.event ↔ ω ∈ Q.event := by
  have h (x : Site) : mirror x ∈ openSites (mirrored ω) ∩ R.sites ↔
      x ∈ openSites ω ∩ Q.sites := by
    simp [same,openSites,mirrored,reflected]
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    refine ⟨mirror x,(start _).mp (by simpa using hx),mirror y,(finish _).mp (by simpa using hy),
      mirror_walk path ?_⟩
    intro i hi
    exact (h (mirror i)).mp (by simpa using hi)
  rintro ⟨x,hx,y,hy,path⟩
  exact ⟨mirror x,(start _).mpr hx,mirror y,(finish _).mpr hy,
    mirror_walk path (fun i hi => (h i).mpr hi)⟩

theorem mirror_price {Q R : Quad} (same : R.sites = reflected Q.sites)
    (start : ∀ i, mirror i ∈ R.source ↔ i ∈ Q.source)
    (finish : ∀ i, mirror i ∈ R.target ↔ i ∈ Q.target) : price Q = price R := by
  have e : mirrored ⁻¹' pivotal R.event 0 = pivotal Q.event 0 := by
    ext ω
    simp only [mem_preimage,pivotal,mem_ofPred,flip_mirrored,mirror_cross same start finish]
  simpa only [e,price] using mirror_law.measureReal_preimage
    (pivot_measurable R).nullMeasurableSet

variable {V : Set Site} {D : Pointed V} {a : Triple}

theorem mirror_exposed {x y : Site} :
    Exposed (reflected V) (mirror x) (mirror y) ↔ Exposed V x y := by
  constructor
  · exact fun h => ⟨reflect_mem.mp h.inside,mt reflect_mem.mpr h.outside,
      by simpa using mirror_adjacent h.adj⟩
  exact fun h => ⟨reflect_mem.mpr h.inside,mt reflect_mem.mp h.outside,mirror_adjacent h.adj⟩

theorem mirror_middle (x y : Site) :
    middle (mirror x) (mirror y) = conj (middle x y) := by simp [middle,mirror_center,map_ofNat]

theorem reverse_contacts (dom : Domain V) (h : Tagged D a) (tip : Corner (D.edge 0)) :
    let R := (reverseChart D (a 0)).quad (mirror_domain dom) (back (turn a))
    (∀ i, mirror i ∈ R.source ↔ i ∈ (D.quad dom a).source) ∧
    (∀ i, mirror i ∈ R.target ↔ i ∈ (D.quad dom a).target) := by
  have x := (h.range 0).1
  have y := (h.range 2).2
  have z := h.first
  have w := h.next
  dsimp only
  constructor <;> intro i <;>
    simp only [Pointed.quad,mem_ofPred,back₀,back₁,back₂,turn₀,turn₁,turn₂,
      sub_sub_cancel,mem_Ioo] <;> rw [mirror_bij.2.exists] <;>
    simp only [mirror_exposed,mirror_middle] <;> apply exists_congr <;> intro j <;>
    apply and_congr_right <;> intro e <;> rw [offset_reverse e.mem (h.range 0)]
  · have hi := D.offset_lt e.mem (tip.not_middle e.adj).symm
    have lo := D.offset_pos (middle i j)
    split_ifs <;> constructor <;> intro a' <;> linarith
  have hi := D.offset_lt e.mem (tip.not_middle e.adj).symm
  have lo := D.offset_pos (middle i j)
  split_ifs <;> constructor <;> intro a' <;> constructor <;> linarith

theorem backwards {Q : Quad} (marked : MarkedQuad Q) :
    ∃ R : Quad, MarkedQuad R ∧ Same Q R ∧ R.offsets = back (turn Q.offsets) := by
  obtain ⟨V,dom,D,a,tip,tag,rfl⟩ := marked
  let R := (reverseChart D (a 0)).quad (mirror_domain dom) (back (turn a))
  have start : Corner ((reverseChart D (a 0)).edge 0) := by
    rw [reverse_edge,sub_zero]
    exact mirror_corner (tag.corner 0)
  refine ⟨R,⟨_,mirror_domain dom,_,_,start,back_tags (turn_tags tag tip),rfl⟩,
    ⟨?_,(mirror_radius D.toDiskMap).symm,?_,?_⟩,rfl⟩
  · have e : reflected V = mirror '' V := by
      ext x
      exact ⟨fun hx => ⟨mirror x,hx,mirror_twice x⟩,
        by rintro ⟨y,hy,rfl⟩;exact reflect_mem.mpr hy⟩
    change V.ncard = (reflected V).ncard
    rw [e,ncard_image_of_injective _ mirror_bij.1]
  · obtain ⟨s,t⟩ := reverse_contacts dom tag tip
    exact mirror_price rfl s t
  intro p
  change mass p a = mass p (back (turn a))
  rw [mass_back,mass_turn]

theorem choose_tip {Q : Quad} (marked : MarkedQuad Q) :
    ∃ R : Quad, MarkedQuad R ∧ Same Q R ∧ maximal R.offsets := by
  rcases maximal_turn Q.offsets with a|a|a|a
  · exact ⟨Q,marked,Same.refl Q,a⟩
  · obtain ⟨R,m,s,e⟩ := backwards marked
    exact ⟨R,m,s,e.symm ▸ maximal_back a⟩
  · obtain ⟨R,m,s,e⟩ := opposite marked
    exact ⟨R,m,s,e.symm ▸ a⟩
  obtain ⟨R,m,s,e⟩ := opposite marked
  obtain ⟨T,n,b,h⟩ := backwards m
  rw [e] at h
  exact ⟨T,n,s.trans b,h.symm ▸ maximal_back a⟩

#print axioms choose_tip
end KiwiLean.R404.Triangular.PivotalAngle
