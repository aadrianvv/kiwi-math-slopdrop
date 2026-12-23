import KiwiLean.R412.SearchGraphTransport
import KiwiLean.R412.SearchRulerCast
import KiwiLean.R412.AxisTransport

/-! Reconstruction of a real feasible slack witness after a simultaneous
change of graph representation, forest labels and route names. Axis
coordinate functions and all original subarc flow inequalities are
preserved; each individual ruler also retains its entire ordered site list. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open Finset
noncomputable section
namespace KiwiLean.R412.Adaptive
variable {X Y E : Type*} {n m : ℕ} {a b : ℝ} [MetricSpace Y]

namespace ProjectionAxis
def readAxis (h : a=b) (Q : ProjectionAxis X b) : ProjectionAxis X a := h.symm ▸ Q
theorem readAxis_t (h : a=b) (Q : ProjectionAxis X b) : (readAxis h Q).t=Q.t := by subst b; rfl

def readSites {Q : ProjectionAxis X b} (d : a=b) (s : n=m) (A : Q.Sites m) : (readAxis d Q).Sites n := by
  subst b; subst m; exact A

def readRuler (d : a=b) (s : n=m) (r : Ruler X m b) : Ruler X n a := by
  subst b; subst m; exact r

theorem readRuler_agrees {Q : ProjectionAxis X b} (d : a=b) (s : n=m)
    (A : Q.Sites m) (r : Ruler X n a) (u : Ruler X m b) (h : r=readRuler d s u)
    (ha : u=A.ruler u.paired u.tied u.norm_ge) :
    r=(readSites d s A).ruler r.paired r.tied r.norm_ge := by
  subst b; subst m; change r=u at h; subst r; exact ha

theorem readRuler_pair (d : a=b) (s : n=m) (u : Ruler X m b) : (readRuler d s u).paired=u.paired := by
  subst b; subst m; rfl
theorem readRuler_tie (d : a=b) (s : n=m) (u : Ruler X m b) : (readRuler d s u).tied=u.tied := by
  subst b; subst m; rfl

theorem carries_read (d : a=b) (T : Host Y E) (A : E → ProjectionAxis X b) (w : Parts X E) (x y : Y) :
    w.Carries T (fun e => readAxis d (A e)) x y ↔ w.Carries T A x y := by subst b; rfl
end ProjectionAxis

namespace Sheet
open ProjectionAxis
variable {I J B C L M : Type*} {N : ℕ}
  {S : Sheet X I B L E N} {U : Sheet X J C M E N}
  {i : I ≃ J} {j : L ≃ M} (labels : Interpolation.LabelMatch S.labels U.labels i)
  (hg : S.graph=U.graph) (hd : S.D=U.D) (hs : ∀ e,S.steps e=U.steps e)
  (hr : ∀ e,S.ruler e=readRuler hd (hs e) (U.ruler e))
  (sup : ∀ e,S.support e=U.support e) {F : Interpolation U.graph Y} {T : Host Y E}
  (Q : U.Transport F T)
  (route : ∀ x y o,S.atlas.path x y (localRoute o) → U.atlas.path x y (localRoute (o.map j)))
  (legs : ∀ x y o,(U.parts x y (localRoute (o.map j))).Carries T Q.axis (F.send x) (F.send y) →
    (S.parts x y (localRoute o)).Carries T Q.axis (F.send x) (F.send y))

def transport_on_input : S.Transport (F.readOn hg) T where
  axis e := readAxis hd (Q.axis e)
  sites e := readSites hd (hs e) (Q.sites e)
  agrees e := readRuler_agrees hd (hs e) (Q.sites e) _ _ (hr e) (Q.agrees e)
  paired e x y h := by
    rw [readAxis_t]
    apply Q.paired
    rwa [hr,readRuler_pair] at h
  zeros e x y h := by
    rw [readAxis_t]
    apply Q.zeros
    rwa [hr,readRuler_tie] at h
  projects e := by
    rw [readAxis_t]
    exact labels.projects F hg (sup e) (Q.projects e)
  localFlows x y o h := (carries_read hd T Q.axis _ _ _).mpr (legs _ _ _ (Q.localFlows _ _ _ (route _ _ _ h)))

#print axioms transport_on_input
end Sheet
end KiwiLean.R412.Adaptive
