import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic

/-! No invocation of the critical cluster theorem in a multiply connected
domain: a small rectangular patch, or an overlap of such patches, minus a
single larger rectangular hole is star-shaped whenever nonempty. This
applies to a straight side and a reentrant hole corner alike. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.GPSPatch

/-- A window shorter than the interval removed cannot straddle both sides
at once. Choose a common extreme point of every side that remains. -/
private theorem anchor {W:Set ℝ} (non:W.Nonempty) (l r:ℝ)
    (short:∀u∈W,∀v∈W,v-u≤r-l):∃c∈W,(∀ u ∈ W, u < l → c < l) ∧ (∀ u ∈ W, r < u → r < c):=by
  by_cases L : ∃ u ∈ W, u < l
  · obtain ⟨x,hx,xl⟩:=L
    exact ⟨x,hx,fun _ _ _=>xl,fun y hy ry=>by linarith only [xl,ry,short x hx y hy]⟩
  · by_cases R : ∃ v ∈ W, r < v
    · obtain ⟨v,hv,rv⟩:=R
      exact ⟨v,hv,fun x hx xl=>(L ⟨x,hx,xl⟩).elim,fun _ _ _=>rv⟩
    · obtain ⟨x,hx⟩:=non
      exact ⟨x,hx,fun y hy yl=>(L ⟨y,hy,yl⟩).elim,fun y hy ry=>(R ⟨y,hy,ry⟩).elim⟩

theorem clip_star {A B:Set ℝ} (ca:Convex ℝ A) (cb:Convex ℝ B) (l r s t:ℝ)
    (wa:∀u∈A,∀v∈A,v-u≤r-l) (wb:∀u∈B,∀v∈B,v-u≤t-s)
    (non:((A×ˢB) \ (Icc l r ×ˢ Icc s t)).Nonempty):
    ∃p∈(A×ˢB) \ (Icc l r ×ˢ Icc s t),StarConvex ℝ p ((A×ˢB) \ (Icc l r ×ˢ Icc s t)):=by
  obtain ⟨z,⟨za,zb⟩,notZ⟩:=non
  obtain ⟨x,xa,xl,xr⟩:=anchor ⟨z.1,za⟩ l r wa
  obtain ⟨y,yb,ys,yt⟩:=anchor ⟨z.2,zb⟩ s t wb
  have far {u v:ℝ} (a:u∈A) (b:v∈B) (out:¬(u∈Icc l r ∧ v∈Icc s t)):
      (u<l ∧ x<l) ∨ (r<u ∧ r<x) ∨ (v<s ∧ y<s) ∨ (t<v ∧ t<y):=by
    rcases lt_or_ge u l with H|H
    · exact Or.inl ⟨H,xl _ a H⟩
    rcases lt_or_ge r u with J|J
    · exact Or.inr (Or.inl ⟨J,xr _ a J⟩)
    rcases lt_or_ge v s with K|K
    · exact Or.inr (Or.inr (Or.inl ⟨K,ys _ b K⟩))
    rcases lt_or_ge t v with L|L
    · exact Or.inr (Or.inr (Or.inr ⟨L,yt _ b L⟩))
    exact (out ⟨⟨H,J⟩,⟨K,L⟩⟩).elim
  refine ⟨(x,y),⟨⟨xa,yb⟩,?_⟩,?_⟩
  · intro IN;rcases far za zb notZ with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
    · exact h.not_ge IN.1.1
    · exact h.not_ge IN.1.2
    · exact h.not_ge IN.2.1
    · exact h.not_ge IN.2.2
  · rintro ⟨u,v⟩ ⟨⟨ua,vb⟩,out⟩ a b ha hb eq
    refine ⟨⟨ca xa ua ha hb eq,cb yb vb ha hb eq⟩,?_⟩
    intro I
    rcases far ua vb out with ⟨u1,x1⟩|⟨u2,x2⟩|⟨v1,y1⟩|⟨v2,y2⟩
    · exact (show a • x+b • u<l from (convex_Iio l (𝕜:=ℝ)) x1 u1 ha hb eq).not_ge I.1.1
    · exact (show r<a • x+b • u from (convex_Ioi r (𝕜:=ℝ)) x2 u2 ha hb eq).not_ge I.1.2
    · exact (show a • y+b • v<s from (convex_Iio s (𝕜:=ℝ)) y1 v1 ha hb eq).not_ge I.2.1
    · exact (show t<a • y+b • v from (convex_Ioi t (𝕜:=ℝ)) y2 v2 ha hb eq).not_ge I.2.2

theorem clip_simplyConnected {A B:Set ℝ} (ca:Convex ℝ A) (cb:Convex ℝ B) (l r s t:ℝ)
    (wa:∀u∈A,∀v∈A,v-u≤r-l) (wb:∀u∈B,∀v∈B,v-u≤t-s)
    (non:((A×ˢB) \ (Icc l r ×ˢ Icc s t)).Nonempty):
    SimplyConnectedSpace ↥((A×ˢB) \ (Icc l r ×ˢ Icc s t)):=by
  obtain ⟨_,_,star⟩:=clip_star ca cb l r s t wa wb non
  let :=star.contractibleSpace non
  infer_instance

#print axioms clip_star
#print axioms clip_simplyConnected
end KiwiLean.R404.GPSPatch
