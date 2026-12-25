import KiwiLean.R420.FiniteWallInterval
import KiwiLean.R420.GenericWallPath
import KiwiLean.R420.AffineWallRoots
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Module

/-! A true finite convex-chamber propagation theorem. Any property of
ordinary chambers preserved across a segment meeting at most one wall
is preserved between arbitrary ordinary support vectors in a convex open
positive-support region. Distinct walls are never hit simultaneously. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module Filter Topology Set
set_option autoImplicit false
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def seg (a b : E) (t : ℝ) : E := (1-t) • a+t • b

theorem seg_comp (a b : E) (x y u : ℝ) :
    seg (seg a b x) (seg a b y) u = seg a b ((1-u)*x+u*y) := by
  simp only [seg,smul_add,smul_smul]
  module

theorem seg_reverse (a b : E) (t : ℝ) : seg b a (1-t) = seg a b t := by
  simp only [seg,sub_sub_cancel]
  exact add_comm _ _

def ordinary (f : I→Dual ℝ E) (a : E) := ∀ i, f i a ≠ 0

def oneWall (f : I→Dual ℝ E) (a b : E) : Prop :=
  ∀ i j, (∃ t∈Ioo (0:ℝ) 1, f i (seg a b t)=0) →
    (∃ t∈Ioo (0:ℝ) 1, f j (seg a b t)=0) → i=j

theorem chamber_segment_transfer (f : I→Dual ℝ E) (C : Set E) (convex : Convex ℝ C)
    (P : E→Prop)
    (step : ∀ a b, a∈C → b∈C → ordinary f a → ordinary f b → oneWall f a b → P a → P b)
    {a b : E} (ha : a∈C) (hb : b∈C) (oa : ordinary f a) (ob : ordinary f b)
    (noCollision : ∀ i j, i≠j → ∀ t : ℝ, f i (seg a b t)=0 → f j (seg a b t)≠0)
    (pa : P a) : P b := by
  classical
  let c (i : I) := f i a
  let m (i : I) := f i b-f i a
  let T := affineRoots c m
  have formula (i : I) (t : ℝ) : f i (seg a b t)=c i+t*m i := by
    simp only [seg,map_add,map_smul,smul_eq_mul,c,m]
    ring
  have root (t : ℝ) : t∈T ↔ ∃ i,f i (seg a b t)=0 := by
    simp_rw [formula]
    exact mem_affineRoots c m oa
  have free (t : ℝ) (nt : t∉T) : ordinary f (seg a b t) :=
    fun i hi => nt ((root t).mpr ⟨i,hi⟩)
  have f0 : (0:ℝ)∉T := by
    intro ht
    obtain ⟨i,hi⟩ := (root 0).mp ht
    exact oa i (by simpa [seg] using hi)
  have f1 : (1:ℝ)∉T := by
    intro ht
    obtain ⟨i,hi⟩ := (root 1).mp ht
    exact ob i (by simpa [seg] using hi)
  have inside (t : ℝ) (h0 : 0≤t) (h1 : t≤1) : seg a b t∈C :=
    convex ha hb (sub_nonneg.mpr h1) h0 (sub_add_cancel _ _)
  have interval_step (x y : ℝ) (x0 : 0≤x) (xy : x≤y) (y1 : y≤1)
      (nx : x∉T) (ny : y∉T) (few : (crossings T x y).card≤1) :
      P (seg a b x) → P (seg a b y) := by
    apply step _ _ (inside x x0 (xy.trans y1)) (inside y (x0.trans xy) y1)
        (free x nx) (free y ny)
    intro i j hi hj
    by_cases same : x=y
    · subst y
      obtain ⟨t,_,hz⟩ := hi
      have e : seg (seg a b x) (seg a b x) t=seg a b x := by
        simp only [seg,← add_smul,sub_add_cancel,one_smul]
      exact ((free x nx i) (e ▸ hz)).elim
    have lt : x<y := lt_of_le_of_ne xy same
    obtain ⟨u,hu,eu⟩ := hi
    obtain ⟨v,hv,ev⟩ := hj
    rw [seg_comp] at eu ev
    let s (t : ℝ) := (1-t)*x+t*y
    have inner (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : x<s t ∧ s t<y := by
      have p := mul_pos ht.1 (sub_pos.mpr lt)
      have q := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr lt)
      dsimp [s]
      constructor <;> nlinarith
    have su : s u∈crossings T x y := Finset.mem_filter.mpr
      ⟨(root _).mpr ⟨i,eu⟩,(inner _ hu).1,(inner _ hu).2⟩
    have sv : s v∈crossings T x y := Finset.mem_filter.mpr
      ⟨(root _).mpr ⟨j,ev⟩,(inner _ hv).1,(inner _ hv).2⟩
    have eq : s u=s v := Finset.card_le_one.mp few _ su _ sv
    by_contra ne
    exact noCollision i j ne (s u) eu (eq.symm ▸ ev)
  have result := finite_wall_transfer_interval T (fun t => P (seg a b t))
    (show (0:ℝ)≤1 from zero_le_one) f0 f1 interval_step (by simpa [seg] using pa)
  simpa [seg] using result

theorem chamber_connected_transfer (f : I→Dual ℝ E) (C : Set E) (op : IsOpen C)
    (convex : Convex ℝ C) (P : E→Prop)
    (distinct : ∀ i j, i≠j → ∃ z, f i z=0 ∧ f j z≠0)
    (step : ∀ a b, a∈C → b∈C → ordinary f a → ordinary f b → oneWall f a b → P a → P b)
    {a b : E} (ha : a∈C) (hb : b∈C) (oa : ordinary f a) (ob : ordinary f b) (pa : P a) : P b := by
  obtain ⟨c,hc,oc,left,right⟩ := generic_two_segments f a b oa ob distinct op ha
  have pc := chamber_segment_transfer f C convex P step ha hc oa oc left pa
  apply chamber_segment_transfer f C convex P step hc hb oc ob _ pc
  intro i j ne t h hj
  have e := seg_reverse c b t
  have hi' : f i (seg b c (1-t))=0 := by rw [e]; exact h
  have hj' : f j (seg b c (1-t))=0 := by rw [e]; exact hj
  exact right i j ne (1-t) hi' hj'

#print axioms chamber_connected_transfer
end KiwiLean.R420.Wall
