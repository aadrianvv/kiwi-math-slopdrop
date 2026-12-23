import KiwiLean.R412.ForestSheet
import KiwiLean.R412.SearchLegTransport

/-! Relabeling pin indices preserves the actual weighted forest load and
every localized interpolation measurement. The geometry is moved onto the
row's raw Boolean graph without replacing its source map or arcs. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 650000
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Adaptive.Interpolation
open Threshold
variable {X Y I J : Type*} [MetricSpace Y] {G K : SimpleGraph X} (F : Interpolation K Y)

/-- Same map and curves, literally; equality of graph incidence is only
used for the finish proof. -/
def readOn (g : G=K) : Interpolation G Y where
  send := F.send
  curve := F.curve
  speed := F.speed
  start := F.start
  finish x y e := F.finish x y (g ▸ e)
  covers := F.covers

structure LabelMatch (P : Family I X) (Q : Family J X) (a : I ≃ J) : Prop where
  active : ∀ u,u ∈ P.labels ↔ a u ∈ Q.labels
  points : ∀ u,P.points u=Q.points (a u)
  mass : ∀ u,P.mass u=Q.mass (a u)

variable {P : Family I X} {Q : Family J X} {a : I ≃ J} (GQ : LabelMatch P Q a)
  (g : G=K)
include GQ
theorem LabelMatch.window {k : ℝ} (H : F.window Q k) : (F.readOn g).window P k := by
  intro y
  apply Eq.trans_le _ (H y)
  apply Finset.sum_bij (fun u _ => a u)
  · intro u hu
    obtain ⟨hl,hm⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨(GQ.active u).mp hl,?_⟩
    rwa [←GQ.points]
  · intro u _ v _ h
    exact a.injective h
  · intro v hv
    obtain ⟨u,rfl⟩ := a.surjective v
    obtain ⟨hl,hm⟩ := Finset.mem_filter.mp hv
    refine ⟨u,Finset.mem_filter.mpr ⟨(GQ.active u).mpr hl,?_⟩,rfl⟩
    rwa [GQ.points]
  exact fun u _ => GQ.mass u

theorem LabelMatch.projects {S T : Finset X} {p : ℝ → Y} {t : X → ℝ} (s : S=T)
    (H : F.Projects Q T t p) : (F.readOn g).Projects P S t p := by
  intro u hu
  obtain ⟨r,hp,he⟩ := H (a u) ((GQ.active u).mp hu)
  exact ⟨r,fun x hx => hp _ ((GQ.points u) ▸ s ▸ hx),
    fun x hx y hy h => he _ ((GQ.points u) ▸ hx) _ ((GQ.points u) ▸ hy) (g ▸ h)⟩

#print axioms LabelMatch.window
#print axioms LabelMatch.projects
end KiwiLean.R412.Adaptive.Interpolation

namespace KiwiLean.R412.Adaptive
open KiwiLean.R412.Routing
variable {X A B I : Type*} [Fintype X] [Fintype A] [Fintype B] [Fintype I]
  {G H : SimpleGraph X} {o : A → X} {p : B → X} {u v : I → SimpleGraph X} {r q : ℕ}

theorem forest_label_reindex (a : A ≃ B) (hg : G=H) (ho : ∀ z,o z=p (a z)) (ht : u=v) (hr : r=q) :
    Interpolation.LabelMatch (treeLabels G o u r) (treeLabels H p v q)
      (a.prodCongr (Equiv.refl (I×X))) := by
  refine ⟨?_,?_,fun _ => rfl⟩
  · rintro ⟨z,i,x⟩
    simp only [treeLabels,mem_filter,mem_univ,true_and]
    change G.dist (o z) x ≤ r ↔ H.dist (p (a z)) x ≤ q
    rw [hg,ho,hr]
  rintro ⟨z,i,x⟩
  change descendants G (u i) (o z) r x=descendants H (v i) (p (a z)) q x
  rw [hg,ht,ho,hr]

#print axioms forest_label_reindex
end KiwiLean.R412.Adaptive
