import KiwiLean.R404.TriangularPivotalArmEvents
import KiwiLean.R404.TriangularArmIndependence
import KiwiLean.R404.TriangularFreshTrialProbability
/-! Product rule for disjoint finite arm tests on the true Bernoulli lattice. -/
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

theorem box_disjoint' {x y : Site} {u t : ℕ} (h : u+t<latticeDist x y) :
    Disjoint (boxAround x u) (boxAround y t) := by
  refine Set.disjoint_left.mpr ?_
  intro z a b
  have bd := latticeDist_triangle x z y
  rw [latticeDist_comm z y] at bd
  have au : latticeDist x z≤u := a
  have bt : latticeDist y z≤t := b
  omega


end
end KiwiLean.R404.Triangular.Pivotal
