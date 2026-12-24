import KiwiLean.R404.TriangularPivotalScales
import KiwiLean.R404.TriangularPivotalRussoExact

/-! # Product-law costs of the actual Russo pivotal tests

The pivotal flag is independent of the bit at the pivot. Intersect
with the event that this bit is black, at the exact cost (1-p);
the four-arm witness now occurs in the unmodified configuration.
The remaining branch tests use genuinely disjoint subsets of sites. -/

namespace KiwiLean.R404.Triangular.Pivotal

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section

def ReadsSites (U : Set Site) (E : Set Config) : Prop :=
  ∀ a b : Config, (∀ x∈U, a x=b x) → (a∈E ↔ b∈E)

def fillBits (U : Set Site) (a : U → Bool) : Config :=
  fun x => if h : x∈U then a ⟨x,h⟩ else false

theorem ReadsSites.preimage {U : Set Site} {E : Set Config} (h : ReadsSites U E) :
    E = readColors U ⁻¹' {a | fillBits U a∈E} := by
  ext ω
  exact h ω (fillBits U (readColors U ω)) (fun x hx => by simp [fillBits,hx,readColors])

theorem ReadsSites.inter {U V : Set Site} {E F : Set Config}
    (hE : ReadsSites U E) (hF : ReadsSites V F) : ReadsSites (U∪V) (E∩F) := by
  intro a b h
  exact and_congr (hE a b (fun x hx => h x (Or.inl hx)))
    (hF a b (fun x hx => h x (Or.inr hx)))

theorem measureReal_inter_of_reads (p : Set.Icc (0:ℝ) 1) {U V : Set Site} {E F : Set Config}
    (hU : U.Finite) (hV : V.Finite) (off : Disjoint U V) (hE : ReadsSites U E) (hF : ReadsSites V F) :
    (siteLaw p).real (E∩F)=(siteLaw p).real E*(siteLaw p).real F := by
  let : Finite U := hU.to_subtype
  let : Finite V := hV.to_subtype
  have I := iIndepFun.indepFun_set U V off (independent_site_bits p) (fun q => measurable_pi_apply q)
  rw [hE.preimage,hF.preimage]
  simp only [measureReal_def,← ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  exact I.meas_inter ⟨_,(Set.to_countable _).measurableSet,rfl⟩
    ⟨_,(Set.to_countable _).measurableSet,rfl⟩

theorem measureReal_inter_three_of_reads (p : Set.Icc (0:ℝ) 1)
    {U V W : Set Site} {E F G : Set Config}
    (hU : U.Finite) (hV : V.Finite) (hW : W.Finite)
    (uv : Disjoint U V) (uw : Disjoint U W) (vw : Disjoint V W)
    (hE : ReadsSites U E) (hF : ReadsSites V F) (hG : ReadsSites W G) :
    (siteLaw p).real ((E∩F)∩G)=(siteLaw p).real E*(siteLaw p).real F*(siteLaw p).real G := by
  have d : Disjoint (U∪V) W := Set.disjoint_left.mpr fun _ h q =>
    h.elim (fun h => Set.disjoint_left.mp uw h q) (fun h => Set.disjoint_left.mp vw h q)
  rw [measureReal_inter_of_reads p (hU.union hV) hW d (hE.inter hF) hG,
    measureReal_inter_of_reads p hU hV uv hE hF]

theorem reads_fourBox (x : Site) (t : ℕ) :
    ReadsSites (boxAround x t) {ω | FourBox ω x t} := by
  have move {ω ν : Config} (same : ∀ q∈boxAround x t, ω q=ν q) :
      FourBox ω x t → FourBox ν x t := by
    rintro ⟨W⟩
    refine ⟨{ W with colored := ?_ }⟩
    rintro (i|i) q hq
    · have h := W.colored (Sum.inl i) hq
      exact ⟨(same q h.2).symm.trans h.1,h.2⟩
    · have h := W.colored (Sum.inr i) hq
      exact ⟨(same q h.2).symm.trans h.1,h.2⟩
  intro ω ν s
  exact ⟨move s,move (fun q h => (s q h).symm)⟩

theorem reads_threeAnnulus (x : Site) (s t : ℕ) :
    ReadsSites (boxAround x t ∩ (boxAround x (s-1))ᶜ) {ω | ThreeAnnulus ω x s t} :=
  fun _ _ h => ⟨annulus_change h,annulus_change (fun q hq => (h q hq).symm)⟩

theorem reads_openAnnulus (x : Site) (s t : ℕ) :
    ReadsSites (boxAround x t ∩ (boxAround x (s-1))ᶜ) {ω | OpenAnnulus ω x s t} := by
  have move {ω ν : Config} (same : ∀ q∈boxAround x t ∩ (boxAround x (s-1))ᶜ, ω q=ν q) :
      OpenAnnulus ω x s t → OpenAnnulus ν x s t := by
    rintro ⟨a,b,ha,hb,P⟩
    refine ⟨a,b,ha,hb,P.mono ?_⟩
    intro q hq
    exact ⟨(same q hq.2).symm.trans hq.1,hq.2⟩
  intro ω ν h
  exact ⟨move h,move (fun q hq => (h q hq).symm)⟩

theorem reads_fullPlaneArm (x : Site) (u : ℕ) : ReadsSites (boxAround x u) (fullPlaneArm x u) := by
  rw [fullPlaneArm_eq_preimage_box]
  intro ω ν same
  have he : (fun q : boxAround x u => ω q.val) = (fun q : boxAround x u => ν q.val) :=
    funext fun q => same _ q.property
  change (fun q : boxAround x u => ω q.val) ∈ localBoxArm x u ↔
    (fun q : boxAround x u => ν q.val) ∈ localBoxArm x u
  rw [he]

theorem reads_pivot {r : ℝ} (hr : 0<r) (x : Site) :
    ReadsSites (euclideanRussoDisk r ∩ {x}ᶜ) {ω | armPivotal r x ω} := by
  intro ω ν same
  have hit (b : Bool) : EuclideanArm r (Function.update ω x b) ↔
      EuclideanArm r (Function.update ν x b) := by
    apply euclideanArm_agrees_on_finite_disk hr
    intro q hq
    by_cases h : q=x
    · subst q
      simp only [Function.update_self]
    · simpa only [Function.update_of_ne h] using same q ⟨hq,h⟩
  exact and_congr (hit true) (not_congr (hit false))

theorem closed_site_mass (p : Set.Icc (0:ℝ) 1) (x : Site) :
    (siteLaw p).real {ω | ω x=false}=1-(p:ℝ) := by
  change (siteLaw p).real ((fun ω : Config => ω x) ⁻¹' {false}) = _
  rw [← map_measureReal_apply (measurable_pi_apply x) (measurableSet_singleton false),
    siteLaw,Measure.infinitePi_map_eval,bernoulliMeasure_real_apply p (measurableSet_singleton false)]
  simp [unitInterval.symm]

theorem pivot_black_factor (p : Set.Icc (0:ℝ) 1) {r : ℝ} (hr : 0<r) (x : Site) :
    (siteLaw p).real ({ω | armPivotal r x ω} ∩ {ω | ω x=false}) =
    (siteLaw p).real {ω | armPivotal r x ω} * (1-(p:ℝ)) := by
  have off : Disjoint (euclideanRussoDisk r ∩ {x}ᶜ) ({x} : Set Site) :=
    Set.disjoint_left.mpr fun _ h hx => h.2 hx
  have one : ReadsSites ({x} : Set Site) {ω | ω x=false} := by
    intro a b h
    change (a x=false) ↔ (b x=false)
    rw [h x (Set.mem_singleton x)]
  rw [measureReal_inter_of_reads p ((finite_euclideanDisk (r+1)).subset inter_subset_left)
    (finite_singleton _) off (reads_pivot hr x) one,closed_site_mass]

theorem measureReal_pivot_eq_finite (p : Set.Icc (0:ℝ) 1) {r : ℝ} (hr : 0<r) (i : euclideanRussoDisk r) :
    (siteLaw p).real {ω | armPivotal r i.val ω} =
    (colorsOnLaw (euclideanRussoDisk r) p).real (KiwiLean.R404.pivotal (euclideanRussoEvent r) i) := by
  have eq : {ω | armPivotal r i.val ω} =
      readColors (euclideanRussoDisk r) ⁻¹' KiwiLean.R404.pivotal (euclideanRussoEvent r) i :=
    Set.ext fun ω => (finite_pivotal_iff_armPivotal hr i ω).symm
  let : Finite (euclideanRussoDisk r) := (finite_euclideanDisk (r+1)).to_subtype
  rw [eq,← map_measureReal_apply (measurePreserving_readColors _ p).measurable
    (Set.to_countable _).measurableSet,(measurePreserving_readColors _ p).map_eq]

theorem box_disjoint' {x y : Site} {u t : ℕ} (h : u+t<latticeDist x y) :
    Disjoint (boxAround x u) (boxAround y t) := by
  refine Set.disjoint_left.mpr ?_
  intro z a b
  have bd := latticeDist_triangle x z y
  rw [latticeDist_comm z y] at bd
  have au : latticeDist x z≤u := a
  have bt : latticeDist y z≤t := b
  omega

theorem bulk_product (p : Set.Icc (0:ℝ) 1) {r : ℝ} {x : Site} {u k s t : ℕ}
    (hr : 0<r) (hx : x≠0) (hu : u+1<latticeDist 0 x) (hk : 1≤k) (near : k<latticeDist x 0)
    (margin : euclideanRadius x+2*(k:ℝ)<r) (hs : 2≤s) (hst : s≤t)
    (gap : latticeDist 0 x+k<s) (off : u+k<latticeDist 0 x) (out : 2*(t:ℝ)<r) :
    (siteLaw p).real {ω | armPivotal r x ω}*(1-(p:ℝ)) ≤
      (siteLaw p).real (fullPlaneArm 0 u) * (siteLaw p).real {ω | FourBox ω x k} *
        (siteLaw p).real {ω | OpenAnnulus ω 0 s t} := by
  let U := boxAround 0 u
  let V := boxAround x k
  let W := boxAround 0 t ∩ (boxAround 0 (s-1))ᶜ
  have uw : Disjoint U W := Set.disjoint_left.mpr fun z a b => b.2
    (show latticeDist 0 z≤s-1 from (show latticeDist 0 z≤u from a).trans (by omega))
  have vw : Disjoint V W := Set.disjoint_left.mpr fun z a b => b.2
    (show latticeDist 0 z≤s-1 from (latticeDist_triangle 0 x z).trans (by
      have az : latticeDist x z≤k := a
      omega))
  rw [← pivot_black_factor p hr x,
    ← measureReal_inter_three_of_reads p (finite_boxAround 0 u) (finite_boxAround x k)
      ((finite_boxAround 0 t).subset inter_subset_left) (box_disjoint' off) uw vw
      (reads_fullPlaneArm 0 u) (reads_fourBox x k) (reads_openAnnulus 0 s t)]
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro ω h
  have Hp : armPivotal r x ω := h.1
  have Hb : ω x=false := h.2
  obtain ⟨A,B,C⟩ := bulk_tests hr hx Hp hu hk near margin hs hst (by omega) out
  have eid : Function.update ω x false=ω := Hb ▸ Function.update_eq_self _ _
  rw [eid] at B
  exact ⟨⟨A,B⟩,C⟩

theorem outer_product (p : Set.Icc (0:ℝ) 1) {r : ℝ} {x : Site} {u k s t : ℕ}
    (hr : 0<r) (hx : x≠0) (hu : u+1<latticeDist 0 x) (hk : 1≤k) (hkt : k<s)
    (margin : euclideanRadius x+2*(k:ℝ)<r) (hs : 2≤s) (hst : s≤t)
    (ho : t<latticeDist x 0) (off : u+t<latticeDist 0 x) :
    (siteLaw p).real {ω | armPivotal r x ω}*(1-(p:ℝ)) ≤
      (siteLaw p).real (fullPlaneArm 0 u) * (siteLaw p).real {ω | FourBox ω x k} *
        (siteLaw p).real {ω | ThreeAnnulus ω x s t} := by
  let W := boxAround x t ∩ (boxAround x (s-1))ᶜ
  have uw : Disjoint (boxAround 0 u) W := (box_disjoint' off).mono Subset.rfl inter_subset_left
  have vw : Disjoint (boxAround x k) W := Set.disjoint_left.mpr fun z a b => b.2
    (show latticeDist x z≤s-1 from (show latticeDist x z≤k from a).trans (by omega))
  rw [← pivot_black_factor p hr x,
    ← measureReal_inter_three_of_reads p (finite_boxAround 0 u) (finite_boxAround x k)
      ((finite_boxAround x t).subset inter_subset_left) (box_disjoint' (by omega)) uw vw
      (reads_fullPlaneArm 0 u) (reads_fourBox x k) (reads_threeAnnulus x s t)]
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro ω h
  have Hp : armPivotal r x ω := h.1
  have Hb : ω x=false := h.2
  obtain ⟨A,B,C⟩ := outer_tests_with_inner hr hx Hp hu hk (by omega) margin hs hst ho
  have eid : Function.update ω x false=ω := Hb ▸ Function.update_eq_self _ _
  rw [eid] at B
  exact ⟨⟨A,B⟩,C⟩

#print axioms bulk_product
#print axioms outer_product

end
end KiwiLean.R404.Triangular.Pivotal

