module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-! A finite chain of nested positive supports determines a geometric simplex.
If two nonnegative combinations on two such chains agree, cancel equal terms.
The remaining positive and negative chains would have the same largest
support, hence the same top vertex, contrary to their opposite signs. -/
@[expose] public section
namespace KiwiLean.Wave19_1
open Finset
open scoped Classical
noncomputable section

variable {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
variable (ev : I → E →ₗ[ℝ] ℝ) (center : Finset I → E)

def posSupp (x : E) : Finset I := univ.filter fun i => 0 < ev i x

@[simp] theorem mem_posSupp (i : I) (x : E) : i ∈ posSupp ev x ↔ 0 < ev i x := by simp [posSupp]

def CenterChain (s : Finset E) : Prop :=
  (∀ x ∈ s, center (posSupp ev x) = x ∧ (posSupp ev x).Nonempty ∧ ∀ i, 0 ≤ ev i x) ∧
  ∀ x ∈ s, ∀ y ∈ s, posSupp ev x ⊆ posSupp ev y ∨ posSupp ev y ⊆ posSupp ev x

theorem CenterChain.mono {s t : Finset E} (h : CenterChain ev center s) (sub : t ⊆ s) :
    CenterChain ev center t :=
  ⟨fun x hx => h.1 x (sub hx), fun x hx y hy => h.2 x (sub hx) y (sub hy)⟩

private theorem top_support {J : Type*} (v : J → E) {s : Finset J} (hs : s.Nonempty)
    (chain : ∀ a ∈ s, ∀ b ∈ s, posSupp ev (v a) ⊆ posSupp ev (v b) ∨
      posSupp ev (v b) ⊆ posSupp ev (v a)) :
    ∃ a ∈ s, ∀ b ∈ s, posSupp ev (v b) ⊆ posSupp ev (v a) := by
  obtain ⟨a,ha,hm⟩ := s.exists_max_image (fun b => (posSupp ev (v b)).card) hs
  refine ⟨a,ha,fun b hb => ?_⟩
  rcases chain b hb a ha with sub | sub
  · exact sub
  · exact (eq_of_subset_of_card_le sub (hm b hb)).ge

private theorem opposite {J : Type*} (v : J → E) (s : Finset J) (f : J → ℝ)
    (eq : ∑ j ∈ s, f j • v j = 0) (hn : ∀ j ∈ s, ∀ i, 0 ≤ ev i (v j))
    {a : J} (ha : a ∈ s) (hpa : 0 < f a) {i : I} (hi : i ∈ posSupp ev (v a)) :
    ∃ b ∈ s, f b < 0 ∧ i ∈ posSupp ev (v b) := by
  by_contra! no
  have zero := congrArg (ev i) eq
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at zero
  have nn (j) (hj : j ∈ s) : 0 ≤ f j * ev i (v j) := by
    by_cases h : f j < 0
    · have hnot := no j hj h
      simp only [mem_posSupp,not_lt] at hnot
      rw [le_antisymm hnot (hn j hj i),mul_zero]
    · exact mul_nonneg (le_of_not_gt h) (hn j hj i)
  have := single_le_sum nn ha
  have pos := mul_pos hpa ((mem_posSupp ev i _).mp hi)
  linarith

private theorem signed_zero {J : Type*} (v : J → E) (inj : Function.Injective v)
    (s : Finset J) (f : J → ℝ) (eq : ∑ j ∈ s, f j • v j = 0)
    (P N : Finset E) (hP : CenterChain ev center P) (hN : CenterChain ev center N)
    (pos : ∀ j ∈ s, 0 < f j → v j ∈ P) (neg : ∀ j ∈ s, f j < 0 → v j ∈ N) :
    ∀ j ∈ s, f j = 0 := by
  classical
  let p := s.filter (fun j => 0 < f j)
  let n := s.filter (fun j => f j < 0)
  -- Zero coefficients can be ignored, even when their point has negative coordinates.
  let t := s.filter (fun j => f j ≠ 0)
  have zt : ∑ j ∈ t, f j • v j = 0 := by
    rw [← eq,show t = s.filter (fun j => f j ≠ 0) by rfl,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : f j = 0 <;> simp [h]
  have nn (j) (hj : j ∈ t) (i) : 0 ≤ ev i (v j) := by
    obtain ⟨hj,ne⟩ := mem_filter.mp hj
    rcases lt_or_gt_of_ne ne with hn | hp
    · exact (hN.1 _ (neg j hj hn)).2.2 i
    · exact (hP.1 _ (pos j hj hp)).2.2 i
  have pn {a} (ha : a ∈ p) {i} (hi : i ∈ posSupp ev (v a)) :
      ∃ b ∈ n, i ∈ posSupp ev (v b) := by
    obtain ⟨hs,hf⟩ := mem_filter.mp ha
    obtain ⟨b,hb,hb',hbi⟩ := opposite ev v t f zt nn (mem_filter.mpr ⟨hs,hf.ne'⟩) hf hi
    exact ⟨b,mem_filter.mpr ⟨(mem_filter.mp hb).1,hb'⟩,hbi⟩
  have np {a} (ha : a ∈ n) {i} (hi : i ∈ posSupp ev (v a)) :
      ∃ b ∈ p, i ∈ posSupp ev (v b) := by
    obtain ⟨hs,hf⟩ := mem_filter.mp ha
    have nz : ∑ j ∈ t, (-f j) • v j = 0 := by simp [neg_smul,zt]
    obtain ⟨b,hb,hb',hbi⟩ := opposite ev v t (fun j => -f j) nz nn
      (mem_filter.mpr ⟨hs,hf.ne⟩) (neg_pos.mpr hf) hi
    exact ⟨b,mem_filter.mpr ⟨(mem_filter.mp hb).1,neg_neg_iff_pos.mp hb'⟩,hbi⟩
  have p_mem {a} (ha : a ∈ p) := pos a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have n_mem {a} (ha : a ∈ n) := neg a (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have p_empty : ¬ p.Nonempty := by
    intro hp
    obtain ⟨a,ha,topa⟩ := top_support ev v hp (fun j hj k hk => hP.2 _ (p_mem hj) _ (p_mem hk))
    obtain ⟨i,hi⟩ := (hP.1 _ (p_mem ha)).2.1
    obtain ⟨b₀,hb₀,_⟩ := pn ha hi
    obtain ⟨b,hb,topb⟩ := top_support ev v (show n.Nonempty from ⟨b₀,hb₀⟩)
      (fun j hj k hk => hN.2 _ (n_mem hj) _ (n_mem hk))
    have same : posSupp ev (v a) = posSupp ev (v b) := by
      apply Subset.antisymm
      · intro i hi
        obtain ⟨j,hj,hij⟩ := pn ha hi
        exact topb _ hj hij
      · intro i hi
        obtain ⟨j,hj,hij⟩ := np hb hi
        exact topa _ hj hij
    have e : a = b := inj (((hP.1 _ (p_mem ha)).1.symm.trans (congrArg center same)).trans
      (hN.1 _ (n_mem hb)).1)
    exact (mem_filter.mp hb).2.not_gt (e ▸ (mem_filter.mp ha).2)
  intro j hj
  rcases lt_trichotomy (f j) 0 with hn | hz | hp
  · have hjn : j ∈ n := mem_filter.mpr ⟨hj,hn⟩
    obtain ⟨i,hi⟩ := (hN.1 _ (n_mem hjn)).2.1
    obtain ⟨b,hb,_⟩ := np hjn hi
    exact False.elim (p_empty ⟨b,hb⟩)
  · exact hz
  · exact False.elim (p_empty ⟨j,mem_filter.mpr ⟨hj,hp⟩⟩)

def chainComplex : Geometry.SimplicialComplex ℝ E :=
  Geometry.SimplicialComplex.ofErase {s | CenterChain ev center s}
    (by
      intro s hs
      apply LinearIndependent.affineIndependent
      apply linearIndependent_iff'.mpr
      intro t f he
      exact signed_zero ev center Subtype.val Subtype.val_injective t f he s s hs hs
        (fun j _ _ => j.property) (fun j _ _ => j.property))
    (fun _ _ sub h => CenterChain.mono ev center h sub)
    (by
      classical
      intro s hs t ht x hx
      obtain ⟨f,hf,fs,fx⟩ := Finset.mem_convexHull'.mp hx.1
      obtain ⟨g,hg,gs,gx⟩ := Finset.mem_convexHull'.mp hx.2
      let F (v : E) := if v ∈ s then f v else 0
      let G (v : E) := if v ∈ t then g v else 0
      let U := s ∪ t
      have restrict_sum (l : Finset E) (hl : l ⊆ U) (v : E → E) :
          ∑ i ∈ U, (if i ∈ l then v i else 0) = ∑ i ∈ l, v i := by
        rw [← sum_filter]
        congr 1
        ext i
        simp only [mem_filter]
        exact ⟨And.right,fun h => ⟨hl h,h⟩⟩
      have eq : ∑ i ∈ U, (F i - G i) • i = 0 := by
        simp only [sub_smul,sum_sub_distrib,F,G,ite_smul,zero_smul]
        rw [restrict_sum s subset_union_left (fun i => f i • i),restrict_sum t subset_union_right (fun i => g i • i),fx,gx,sub_self]
      have agree := signed_zero ev center id Function.injective_id U (fun i => F i-G i)
        eq s t hs ht (by
          intro j _ h
          change j ∈ s
          by_contra hn
          by_cases h' : j ∈ t <;> simp [F,G,hn,h'] at h
          exact (hg _ h').not_gt h) (by
          intro j _ h
          change j ∈ t
          by_contra hn
          by_cases h' : j ∈ s <;> simp [F,G,hn,h'] at h
          exact (hf _ h').not_gt h)
      have van (v) (hv : v ∈ s) (hn : v ∉ t) : f v = 0 := by
        simpa [F,G,hv,hn] using agree v (mem_union_left _ hv)
      rw [← coe_inter]
      apply Finset.mem_convexHull'.mpr
      refine ⟨f,fun v hv => hf v (mem_inter.mp hv).1,?_,?_⟩
      · rw [← fs]
        exact sum_subset inter_subset_left fun v hv hnot => van v hv (fun h => hnot (mem_inter.mpr ⟨hv,h⟩))
      · rw [← fx]
        exact sum_subset inter_subset_left fun v hv hnot => by
          rw [van v hv (fun h => hnot (mem_inter.mpr ⟨hv,h⟩)),zero_smul])

theorem chainComplex_faces {s : Finset E} :
    s ∈ (chainComplex ev center).faces ↔ CenterChain ev center s ∧ s.Nonempty := by
  change (CenterChain ev center s ∧ s ∉ ({∅} : Set (Finset E))) ↔ _
  simp [Finset.nonempty_iff_ne_empty]

#print axioms chainComplex
end
end KiwiLean.Wave19_1
