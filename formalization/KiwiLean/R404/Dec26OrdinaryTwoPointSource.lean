import KiwiLean.R404.Dec26OpenPairRead
import KiwiLean.R404.Dec26TwoPointVietoris
import KiwiLean.R404.TriangularCylinderHarris

/-! True unconditioned red two-point relation in each dilated original
room: no ordered catalogue, cutoff, loop orientation or painted hole.
Axial coordinates fix the literal original integer ports. The sole extra
point is placed two units outside the room and cannot pay a thin query. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set TopologicalSpace MeasureTheory RimRead KiwiLean.R404.GPSRoom
open KiwiLean.R404.OrdinaryRelation
open scoped Classical
abbrev PairPoints := (ℝ×ℝ)×(ℝ×ℝ)
abbrev PairCloud := NonemptyCompacts PairPoints
local instance pairMeas : MeasurableSpace PairCloud:=borel _
local instance pairBorel : BorelSpace PairCloud:=⟨rfl⟩
def pairPad (D:Rect):PairPoints:=
  (((D.xhi:ℝ)+2,0),((D.xhi:ℝ)+2,0))
def pairSites (D:Rect)(n:ℕ)(w:Config):Set (Site×Site):=
  {t|Walk ((room D n).sites∩{z|w z=true}) t.1 t.2}
theorem pairSites_finite (D:Rect)(n:ℕ)(w:Config):(pairSites D n w).Finite:=
  ((room D n).finite_sites.prod (room D n).finite_sites).subset
    (by intro t h; change Walk ((room D n).sites∩{z|w z=true}) t.1 t.2 at h; exact ⟨h.1.1,h.target_mem.1⟩)
def pairEmbed (n:ℕ)(v:Site×Site):PairPoints:=(axialAt (mesh n) v.1,axialAt (mesh n) v.2)
def redPairCloud (D:Rect)(n:ℕ)(w:Config):PairCloud:=
  ⟨⟨insert (pairPad D) (pairEmbed n '' pairSites D n w),
    (((pairSites_finite D n w).image _).insert _).isCompact⟩,insert_nonempty ..⟩
theorem redPairCloud_measurable (D:Rect)(n:ℕ):Measurable (redPairCloud D n) := by
  intro U _
  apply ReadsColors.measurableSet (S:=(room D n).sites) _ (room D n).finite_sites
  intro w v eq
  have e: (room D n).sites∩{z|w z=true}=(room D n).sites∩{z|v z=true}:=by
    ext z
    by_cases hz:z∈(room D n).sites
    · simp [hz,eq hz]
    · simp [hz]
  have e':pairSites D n w=pairSites D n v:=by unfold pairSites;rw [e]
  have same:redPairCloud D n w=redPairCloud D n v:=by ext x;change x∈insert _ (_ '' pairSites D n w) ↔ x∈insert _ (_ '' pairSites D n v);rw [e']
  change redPairCloud D n w∈U ↔ redPairCloud D n v∈U
  rw [same]
def pairScore (Q:Query)(t:PairPoints):ℝ:=
  max (rectGauge (lo Q.left) (hi Q.left) t.1) (rectGauge (lo Q.right) (hi Q.right) t.2)
theorem pairScore_continuous (Q:Query):Continuous (pairScore Q):=
  ((continuous_rectGauge _ _).comp continuous_fst).max ((continuous_rectGauge _ _).comp continuous_snd)
theorem pairPad_misses (Q:Query):1≤pairScore Q (pairPad Q.domain):=by
  have h:(Q.left.xhi:ℝ)≤Q.domain.xhi:=by exact_mod_cast Q.left_inside.2.1
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  change 1≤(Q.domain.xhi:ℝ)+2-(Q.left.xhi:ℝ)
  linarith
theorem actual_red_relation (Q:Query)(red:Q.colour=true)(n:ℕ)(w:Config){h:ℝ}(small:h≤1):
    w∈Q.openAt h h n ↔ cheapest (pairScore Q) (pairScore_continuous Q) (redPairCloud Q.domain n w)<h := by
  rw [cheapest_lt]
  unfold Query.openAt colourCross across
  simp only [red,mem_ofPred_eq]
  constructor
  · rintro ⟨x,hx,y,hy,walk⟩
    refine ⟨pairEmbed n (x,y),mem_insert_of_mem _ (mem_image_of_mem _ walk),?_⟩
    change max _ _<h
    apply max_lt
    · simpa only [openPort,mem_preimage,mem_ofPred_eq,cart_axes_center,pairEmbed] using hx
    · simpa only [openPort,mem_preimage,mem_ofPred_eq,cart_axes_center,pairEmbed] using hy
  · rintro ⟨t,mt,lt⟩
    change t∈insert _ (_ '' pairSites Q.domain n w) at mt
    rcases mt with eq | ⟨⟨x,y⟩,walk,rfl⟩
    · exact False.elim ((not_lt_of_ge ((pairPad_misses Q).trans' small)) (eq ▸ lt))
    · have ab:=max_lt_iff.mp lt
      refine ⟨x,?_,y,?_,walk⟩
      · simpa only [openPort,mem_preimage,mem_ofPred_eq,cart_axes_center,pairEmbed] using ab.1
      · simpa only [openPort,mem_preimage,mem_ofPred_eq,cart_axes_center,pairEmbed] using ab.2

#print axioms actual_red_relation
#print axioms redPairCloud_measurable
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end

