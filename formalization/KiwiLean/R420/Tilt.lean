module

public import KiwiLean.R420.Center
import Mathlib.Tactic.Linarith

public section

/-! # A section with no crossing edges

A linear inequality valid on all zero vertices can be extended to
the whole polytope by adjusting its slope along the separating height.
Indeed a violated pair of slope bounds would give a strict half-space
meeting both sides while avoiding the separating vertices.
-/
noncomputable section
namespace KiwiLean.R420.Section
open Module P26a.FaceRing P26a.Koszul
set_option autoImplicit false

variable {V W : Type*} [Fintype V] {B : Submodule ℝ (V → ℝ)}
    {adj : V → V → Prop} {h : V → ℝ}
    (G : PolyGraph B adj) (sep : Separates adj h)

include G sep

omit [Fintype V] in
private theorem labelled : Labelled adj (fun i => h i = 0) (fun i => 0 < h i) := by
  intro i j hi hj e
  apply propext
  constructor
  · intro pi
    exact (lt_or_gt_of_ne hj).resolve_left (fun nj => sep.noCross _ _ pi nj e)
  intro pj
  exact (lt_or_gt_of_ne hi).resolve_left (fun ni => sep.noCross _ _ pj ni (G.symm _ _ e))

private theorem no_pair {b : V → ℝ} (hb : b ∈ B) (valid : ∀ i, h i = 0 → b i ≤ 0)
    {i j : V} (pi : 0 < h i) (nj : h j < 0) (bi : 0 < b i) (bj : 0 < b j) : False := by
  have eq := G.positive hb (fun v => 0 < h v)
    (fun v w pv pw => labelled G sep v w
      (fun z => pv.not_ge (valid v z)) (fun z => pw.not_ge (valid w z))) i j bi bj
  exact nj.not_ge (le_of_lt (eq.mp pi))

variable (hh : h ∈ B)
include hh

theorem tilt {b : V → ℝ} (hb : b ∈ B) (valid : ∀ i, h i = 0 → 0 ≤ b i) :
    ∃ c : ℝ, ∀ i, 0 ≤ b i + c * h i := by
  obtain ⟨v,hv⟩ := sep.pos
  let S := Finset.univ.filter (fun i => 0 < h i)
  obtain ⟨u,hu,high⟩ := Finset.exists_max_image S (fun i => -b i / h i)
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  let c := -b u / h u
  have pu := (Finset.mem_filter.mp hu).2
  have eq : b u + c*h u = 0 := by
    rw [show c*h u = -b u from div_mul_cancel₀ _ pu.ne',add_neg_cancel]
  refine ⟨c,fun i => ?_⟩
  rcases lt_trichotomy 0 (h i) with pi|zi|ni
  · have le := (div_le_iff₀ pi).mp (high i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pi⟩))
    exact neg_le_iff_add_nonneg'.mp le
  · rw [← zi,mul_zero,add_zero]
    exact valid _ zi.symm
  by_contra! neg
  let t := (b i + c*h i) / h i / 2
  have tp : 0 < t := half_pos (div_pos_of_neg_of_neg neg ni)
  apply no_pair G sep (B.sub_mem (B.smul_mem t hh) (B.add_mem hb (B.smul_mem c hh))) _ pu ni
  · change 0 < t * h u - (b u + c*h u)
    rw [eq,sub_zero]
    exact mul_pos tp pu
  · change 0 < t * h i - (b i + c*h i)
    have v : t * h i = (b i + c*h i) / 2 := by
      unfold t
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ ni.ne]
    linarith
  intro j hj
  change t*h j - (b j + c*h j) ≤ 0
  rw [hj,mul_zero,mul_zero,add_zero]
  exact sub_nonpos.mpr (valid _ hj)

theorem proportional {b : V → ℝ} (hb : b ∈ B) (valid : ∀ i, h i = 0 → b i = 0) :
    ∃ c : ℝ, b = c • h := by
  obtain ⟨v,hv⟩ := sep.pos
  obtain ⟨w,hw⟩ := sep.neg
  have mem : h ∈ FlatForms B (fun i => h i = 0) := ⟨hh,fun _ e => e⟩
  have flat : Flat B (fun i => h i = 0) := fun _ h' => ⟨_,mem,h'⟩
  exact G.proportional flat (labelled G sep) hv.ne' hw.ne
    (fun e => hw.not_ge (le_of_lt (e.mp hv))) mem hv ⟨hb,valid⟩

variable {ι : W ↪ V} (zero : ∀ i, i ∈ Set.range ι ↔ h i = 0)
include zero
omit hh

theorem dimension {H : Submodule ℝ (V → ℝ)} (le : H ≤ B) (mem : h ∈ H) :
    finrank ℝ (H.map (LinearMap.funLeft ℝ ℝ ι)) + 1 = finrank ℝ H := by
  let f := (LinearMap.funLeft ℝ ℝ ι).comp H.subtype
  let a : H := ⟨h,mem⟩
  have ne : a ≠ 0 := by
    obtain ⟨i,hi⟩ := sep.pos
    exact fun e => hi.ne' (congrArg (fun v : H => v.val i) e)
  have ker : f.ker = ℝ ∙ a := by
    apply le_antisymm
    · intro b hb
      have z (i : V) (eq : h i = 0) : b.val i = 0 := by
        obtain ⟨j,rfl⟩ := (zero i).mpr eq
        exact congrFun (LinearMap.mem_ker.mp hb) j
      obtain ⟨c,hc⟩ := proportional G sep (le mem) (le b.property) z
      exact Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext hc.symm⟩
    rw [Submodule.span_singleton_le_iff_mem]
    apply LinearMap.mem_ker.mpr
    exact funext fun j => (zero _).mp (Set.mem_range_self j)
  have rank := f.finrank_range_add_finrank_ker
  rw [ker,finrank_span_singleton ne] at rank
  have range : LinearMap.range f = H.map (LinearMap.funLeft ℝ ℝ ι) := by
    rw [show f = (LinearMap.funLeft ℝ ℝ ι).comp H.subtype from rfl,LinearMap.range_comp,
      Submodule.range_subtype]
  rwa [range] at rank

omit G sep
variable [DecidableEq V] {Δ : Complex V}
    (P : PolyGraph B (adjacent Δ)) (e : Separates (adjacent Δ) h)
include P e hh

theorem boundary (p : Boundary Δ B) :
    Boundary (induced Δ ι) (B.map (LinearMap.funLeft ℝ ℝ ι)) := by
  classical
  intro s
  constructor
  · intro face
    obtain ⟨f,hf,nonneg,_,eq⟩ := (p _).mp face
    refine ⟨_,⟨_,hf,rfl⟩,(fun i => nonneg _),?_,?_⟩
    · by_contra! no
      have val (i : V) (hi : h i = 0) : f i ≤ 0 := by
        obtain ⟨j,rfl⟩ := (zero _).mpr hi
        exact no j
      obtain ⟨v,hv⟩ := e.pos
      obtain ⟨w,hw⟩ := e.neg
      have pos (i : V) (hi : h i ≠ 0) : 0 < f i := by
        apply lt_of_le_of_ne (nonneg i)
        intro z
        obtain ⟨j,_,hj⟩ := Finset.mem_map.mp ((eq _).mpr z.symm)
        exact hi ((zero _).mp ⟨j,hj⟩)
      exact no_pair P e hf val hv hw (pos _ hv.ne') (pos _ hw.ne)
    intro i
    change i ∈ s ↔ f (ι i) = 0
    rw [← eq,Finset.mem_map']
  rintro ⟨_,⟨f,hf,rfl⟩,le,⟨w,hw⟩,eq⟩
  have val (i : V) (hi : h i = 0) : 0 ≤ f i := by
    obtain ⟨j,rfl⟩ := (zero _).mpr hi
    exact le j
  obtain ⟨c,nonneg⟩ := tilt P e hh hf val
  let g := f + c • h
  have agree (i : W) : g (ι i) = f (ι i) := by
    change f (ι i) + c * h (ι i) = _
    rw [(zero _).mp (Set.mem_range_self _),mul_zero,add_zero]
  let t := Finset.univ.filter (fun i => g i = 0)
  have mem (i) : i ∈ t ↔ g i = 0 := by simp [t]
  have pos : 0 < g (ι w) := by rw [agree]; exact hw
  change Δ.face (s.map ι)
  apply Δ.down _ ((p t).mpr ⟨_,B.add_mem hf (B.smul_mem c hh),nonneg,⟨_,pos⟩,mem⟩)
  intro v hv
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
  rw [mem,agree]
  exact (eq j).mp hj

#print axioms boundary
#print axioms dimension
end KiwiLean.R420.Section
