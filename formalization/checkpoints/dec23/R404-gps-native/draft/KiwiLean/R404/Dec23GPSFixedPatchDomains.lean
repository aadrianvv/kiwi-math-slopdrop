import KiwiLean.R404.Dec23GPSFixedPatchCover
import KiwiLean.R404.Dec23GPSLocalPatchShape

/-! Patches and their intersections have genuine simply connected residual
domains despite arbitrarily many holes in the original frame. These are
fixed polygonal domains before the mesh is sampled, not random punctures
fed silently to the simply-connected CCK scaling theorem. -/
noncomputable section
open Real Set Function Metric
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Grid

theorem clipped_fixed_rect {I:Type*} (p:I→ℝ×ℝ) {ρ w:ℝ} {A B:Set ℝ}
    (ca:Convex ℝ A) (cb:Convex ℝ B)
    (wa:∀u∈A,∀v∈A,v-u≤w) (wb:∀u∈B,∀v∈B,v-u≤w)
    (short:w≤2*ρ) (sep:∀i j,i≠j→2*ρ+w<dist (p i) (p j))
    (non:((A×ˢB) \ (⋃i,Metric.closedBall (p i) ρ)).Nonempty):
    SimplyConnectedSpace ↥((A×ˢB) \ (⋃i,Metric.closedBall (p i) ρ)):=by
  let W:=A×ˢB
  have narrow:∀u∈W,∀v∈W,dist u v≤w:=by
    rintro ⟨x,y⟩ ⟨xa,yb⟩ ⟨x',y'⟩ ⟨xa',yb'⟩
    rw [Prod.dist_eq,max_le_iff]
    exact ⟨abs_le.mpr ⟨by linarith only [wa x xa x' xa'],wa x' xa' x xa⟩,
      abs_le.mpr ⟨by linarith only [wb y yb y' yb'],wb y' yb' y yb⟩⟩
  have one:=at_most_one p narrow sep
  rcases remove_local (fun i=>Metric.closedBall (p i) ρ) one with empty|⟨i,any⟩
  · rw [empty] at non ⊢
    let := (ca.prod cb).contractibleSpace non
    infer_instance
  · have eq:Metric.closedBall (p i) ρ=Icc ((p i).1-ρ) ((p i).1+ρ) ×ˢ Icc ((p i).2-ρ) ((p i).2+ρ):=by
      ext z
      simp only [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Set.mem_prod,Set.mem_Icc,abs_le]
      constructor <;> rintro ⟨⟨h1,h2⟩,h3,h4⟩ <;> exact ⟨⟨by linarith only [h1,h2],by linarith only [h1,h2]⟩,by linarith only [h3,h4],by linarith only [h3,h4]⟩
    rw [any,eq] at non ⊢
    exact GPSPatch.clip_simplyConnected ca cb _ _ _ _ (fun u hu v hv=>by linarith only [wa u hu v hv,short])
      (fun u hu v hv=>by linarith only [wb u hu v hv,short]) non

/-- This covers an overlap of any number of little windows and a bounded
outer rectangular frame: intersections of intervals are convex and the
bounds of any one containing little window control both side lengths. -/
theorem clipped_overlap {I K:Type*} (p:I→ℝ×ℝ) {ρ w:ℝ} (A B:K→Set ℝ)
    (ca:∀k,Convex ℝ (A k)) (cb:∀k,Convex ℝ (B k)) (k:K)
    (wa:∀u∈A k,∀v∈A k,v-u≤w) (wb:∀u∈B k,∀v∈B k,v-u≤w)
    (short:w≤2*ρ) (sep:∀i j,i≠j→2*ρ+w<dist (p i) (p j))
    (non:(((⋂j,A j)×ˢ(⋂j,B j)) \ (⋃i,Metric.closedBall (p i) ρ)).Nonempty):
    SimplyConnectedSpace ↥(((⋂j,A j)×ˢ(⋂j,B j)) \ (⋃i,Metric.closedBall (p i) ρ)):=by
  exact clipped_fixed_rect p (convex_iInter ca) (convex_iInter cb)
    (fun u hu v hv=>wa u (Set.mem_iInter.mp hu k) v (Set.mem_iInter.mp hv k))
    (fun u hu v hv=>wb u (Set.mem_iInter.mp hu k) v (Set.mem_iInter.mp hv k)) short sep non

#print axioms clipped_fixed_rect
#print axioms clipped_overlap
end KiwiLean.R404.Triangular.GPSNetwork.Grid
