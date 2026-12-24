import KiwiLean.R404.Dec23GPSCircuitTerminals
import KiwiLean.R404.Dec23GPSProtectedFailure
import KiwiLean.R404.TriangularAnnularTrialsHarris

/-! Genuine physical circuit geometry, independent of signed-clock probability. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSNetwork.Overlap
def apertureFailure {n:ℕ} (W:Finset Site) (D:Set Site) (c:Fin n→Site) (s b:ℕ) (u v:Config):Prop:=
  common (openSites v∩(W:Set Site)) (fun i=>boxAround (c i) s) ∧
  ¬common (openSites u∩D) (fun i=>boxAround (c i) b)

theorem aperture_protected {n:ℕ} (i0:Fin n) (W:Finset Site) (D:Set Site) (c:Fin n→Site)
    (a b t N:ℕ) (room:∀i,boxAround (c i) b⊆D) (apart:∀i,∃j,b+a/4<latticeDist (c i) (c j))
    (deep:20≤a) (span:4*(t+1)<a/4) (bounded:∀k:Fin N,annularTrialScale a k.val≤b)
    (w0 x y:Config) (both:openSites w0⊆openSites x∩openSites y)
    (trials:∀i,∃k:Fin N,∃C:AnnularCandidate (c i) (annularTrialScale a k.val),C.boundary⊆openSites w0)
    (bad:apertureFailure W D c (a/4) b x y):protectedFailure W D t x y:=by
  choose k C op using trials
  have base(i:Fin n):a≤annularTrialScale a (k i):=by
    have H:=annularTrialScale_mono a (Nat.zero_le (k i).val);simpa [annularTrialScale] using H
  have within(i:Fin n):boxAround (c i) (a/4)⊆(C i).inside:=
    fun z hz=>(C i).inner_box_inside (deep.trans (base i)) (show latticeDist (c i) z≤_ from le_trans hz (Nat.div_le_div_right (base i)))
  have rims(i:Fin n):(C i).boundary⊆boxAround (c i) b:=fun _ hz=>((C i).boundary_subset_box hz).trans (bounded _)
  have dis(i:Fin n):∃j,Disjoint (boxAround (c j) (a/4)) (C i).inside:=by
    obtain ⟨j,hj⟩:=apart i;refine ⟨j,disjoint_left.mpr ?_⟩
    intro z hz zz
    have h:latticeDist (c i) z≤b:=((C i).inside_subset_box zz).trans (bounded _)
    have h':latticeDist z (c j)≤a/4:=by rw [latticeDist_comm];exact hz
    exact hj.not_ge ((latticeDist_triangle _ z _).trans (Nat.add_le_add h h'))
  have protect (x y:Config) (both:openSites w0⊆openSites x∩openSites y)
      (bad:apertureFailure W D c (a/4) b x y):protectedFailure W D t x y:=by
    refine ⟨n,i0,fun i=>(C i).boundary,fun i=>(C i).wide (deep.trans (base i)) (span.trans_le (Nat.div_le_div_right (base i))),?_,
      anchors C within dis bad.1,fun H=>bad.2 (looser_targets rims H)⟩
    intro i u hu w hw
    have pit:(C i).boundary⊆(openSites x∩openSites y)∩D:=fun _ hz=>⟨both (op i hz),room i (rims i hz)⟩
    exact ((C i).val.walk_vertices hu hw).mono pit
  exact protect x y both bad
#print axioms aperture_protected
end KiwiLean.R404.Triangular.GPSPlane
