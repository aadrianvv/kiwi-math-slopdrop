module

public import KiwiLean.SpeyerP2bcSupport.P2bActiveNormals

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [Fintype I]

noncomputable def activeConstraints (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (p : V) :
    Finset I := Finset.univ.filter (fun i => a i p = b i)

theorem mem_activeConstraints (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ) (p : V) (i : I) :
    i ∈ activeConstraints a b p ↔ a i p = b i := by
  simp [activeConstraints]

omit [Fintype I] in
theorem bounded_objective_ray (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    {p : V} (hp : HalfspaceFeasible a b p) (d : V) (hd : ∀ i, a i d ≤ 0)
    (q : V →ₗ[ℝ] ℝ) (B : ℝ) (hb : ∀ x, HalfspaceFeasible a b x → q x ≤ B) :
    q d ≤ 0 := by
  by_contra hn
  have pos : 0 < q d := lt_of_not_ge hn
  let t := (B-q p+1)/q d
  have ht : 0 ≤ t := div_nonneg (by linarith [hb p hp]) pos.le
  have h : HalfspaceFeasible a b (p+t • d) := by
    intro i
    simp only [map_add,map_smul,smul_eq_mul]
    linarith [hp i,mul_nonpos_of_nonneg_of_nonpos ht (hd i)]
  have H := hb _ h
  have Ht : t * q d = B-q p+1 := div_mul_cancel₀ _ (ne_of_gt pos)
  simp only [map_add,map_smul,smul_eq_mul,Ht] at H
  linarith

theorem pivot_to_active_constraint (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    {p : V} (hp : HalfspaceFeasible a b p) (d : V)
    (hd : ∀ i ∈ activeConstraints a b p, a i d = 0)
    (hit : ∃ i, 0 < a i d) :
    ∃ t : ℝ, 0 < t ∧ HalfspaceFeasible a b (p+t • d) ∧
      activeConstraints a b p ⊂ activeConstraints a b (p+t • d) := by
  classical
  let L : Finset I := Finset.univ.filter (fun i => 0 < a i d)
  have mem (i : I) : i ∈ L ↔ 0 < a i d := by simp [L]
  have hL : L.Nonempty := by
    obtain ⟨i,hi⟩ := hit
    exact ⟨i,(mem i).mpr hi⟩
  let f (i : I) := (b i-a i p)/(a i d)
  obtain ⟨i,hi,least⟩ := Finset.exists_min_image L f hL
  have ip := (mem i).mp hi
  have ht : 0 < f i := by
    apply div_pos ?_ ip
    apply sub_pos.mpr
    refine lt_of_le_of_ne (hp i) ?_
    intro eq
    exact (ne_of_gt ip) (hd i ((mem_activeConstraints a b p i).mpr eq))
  have fe : HalfspaceFeasible a b (p+f i • d) := by
    intro j
    simp only [map_add,map_smul,smul_eq_mul]
    by_cases hj : 0 < a j d
    · have h1 := (le_div_iff₀ hj).mp (least j ((mem j).mpr hj))
      linarith
    · linarith [hp j,mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hj)]
  refine ⟨f i,ht,fe,Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩⟩
  · intro j hj
    apply (mem_activeConstraints _ _ _ _).mpr
    simp only [map_add,map_smul,smul_eq_mul,hd j hj,mul_zero,add_zero]
    exact (mem_activeConstraints _ _ _ _).mp hj
  · intro eq
    have H : i ∈ activeConstraints a b (p+f i • d) := by
      apply (mem_activeConstraints _ _ _ _).mpr
      simp only [map_add,map_smul,smul_eq_mul,f,div_mul_cancel₀ _ (ne_of_gt ip)]
      ring
    exact (ne_of_gt ip) (hd i (eq.symm ▸ H))

theorem vertex_of_dominating_objective_value (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (full : ∀ d, (∀ i, a i d = 0) → d = 0)
    (q : V →ₗ[ℝ] ℝ) (B : ℝ) (hb : ∀ x, HalfspaceFeasible a b x → q x ≤ B)
    {p : V} (hp : HalfspaceFeasible a b p) :
    ∃ w, HalfspaceFeasible a b w ∧ q p ≤ q w ∧
      (∀ d, (∀ i ∈ activeConstraints a b w, a i d = 0) → d = 0) := by
  classical
  let J := activeConstraints a b p
  let S := Finset.univ \ J
  have aux (S : Finset I) : ∀ p : V, HalfspaceFeasible a b p →
      S = Finset.univ \ activeConstraints a b p →
      ∃ w, HalfspaceFeasible a b w ∧ q p ≤ q w ∧
        (∀ d, (∀ i ∈ activeConstraints a b w, a i d = 0) → d = 0) := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro p hp hS
      by_cases good : ∀ d, (∀ i ∈ activeConstraints a b p, a i d=0) → d=0
      · exact ⟨p,hp,le_rfl,good⟩
      push Not at good
      obtain ⟨d,hd,dne⟩ := good
      have move : ∃ u : V, (∀ i ∈ activeConstraints a b p, a i u=0) ∧
          0 ≤ q u ∧ (∃ i, 0 < a i u) := by
        have first (d : V) (hd : ∀ i ∈ activeConstraints a b p, a i d=0)
            (dn : d≠0) (qs : 0 ≤ q d) :
            ∃ u : V, (∀ i ∈ activeConstraints a b p, a i u=0) ∧
              0 ≤ q u ∧ (∃ i, 0 < a i u) := by
          by_cases h : ∃ i, 0 < a i d
          · exact ⟨d,hd,qs,h⟩
          · have hneg i : a i d ≤ 0 := le_of_not_gt (fun hi=>h ⟨i,hi⟩)
            have qzero := bounded_objective_ray a b hp d hneg q B hb
            refine ⟨-d,fun i hi=>by rw [map_neg,hd i hi,neg_zero],
              by rw [map_neg]; linarith,?_⟩
            by_contra hn
            have hz (i : I) : a i d = 0 := by
              have P := le_of_not_gt (fun h => hn ⟨i,h⟩)
              rw [map_neg] at P
              exact le_antisymm (hneg i) (by linarith)
            exact dn (full _ hz)
        by_cases qs : 0 ≤ q d
        · exact first d hd dne qs
        · apply first (-d) (fun i hi=>by simp [hd i hi]) (neg_ne_zero.mpr dne)
          rw [map_neg]; linarith
      obtain ⟨u,hu,hq,hu'⟩ := move
      obtain ⟨t,ht,htf,larger⟩ := pivot_to_active_constraint a b hp u hu hu'
      let p' := p+t • u
      have lt : Finset.univ \ activeConstraints a b p' ⊂ S := by
        rw [hS]
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff (fun _ h=>h) larger.le,?_⟩
        intro heq
        obtain ⟨i,hi,hn⟩ := Finset.exists_of_ssubset larger
        have K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
        rw [← heq] at K
        exact (Finset.mem_sdiff.mp K).2 hi
      obtain ⟨w,hw,hdom,hv⟩ := ih _ lt p' htf rfl
      refine ⟨w,hw,?_ ,hv⟩
      apply le_trans ?_ hdom
      simp only [p',map_add,map_smul,smul_eq_mul]
      linarith [mul_nonneg ht.le hq]
  exact aux S p hp rfl

theorem feasible_vertex_unique (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (x y : V) (E : activeConstraints a b x = activeConstraints a b y)
    (hx : ∀ d, (∀ i ∈ activeConstraints a b x, a i d = 0) → d = 0) : x=y := by
  apply sub_eq_zero.mp
  apply hx
  intro i hi
  rw [map_sub,(mem_activeConstraints _ _ _ _).mp hi,
    (mem_activeConstraints _ _ _ _).mp (E ▸ hi),sub_self]

theorem bounded_objective_attains (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (full : ∀ d, (∀ i, a i d = 0) → d = 0)
    (q : V →ₗ[ℝ] ℝ) (B : ℝ) (hb : ∀ x, HalfspaceFeasible a b x → q x ≤ B)
    (hne : ∃ p, HalfspaceFeasible a b p) :
    ∃ p, HalfspaceFeasible a b p ∧ (∀ x, HalfspaceFeasible a b x → q x ≤ q p) := by
  classical
  let W := { x : V // HalfspaceFeasible a b x ∧
    ∀ d, (∀ i ∈ activeConstraints a b x, a i d = 0) → d = 0 }
  have inj : Function.Injective (fun w : W => activeConstraints a b w.val) := by
    intro x y he
    exact Subtype.ext (feasible_vertex_unique a b _ _ he x.property.2)
  let : Fintype W := Fintype.ofInjective _ inj
  obtain ⟨p,hp⟩ := hne
  obtain ⟨w,hw,_,hwi⟩ := vertex_of_dominating_objective_value a b full q B hb hp
  have H : (Finset.univ : Finset W).Nonempty := ⟨⟨w,hw,hwi⟩,Finset.mem_univ _⟩
  obtain ⟨v,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset W) (fun v => q v.val) H
  refine ⟨v.val,v.property.1,?_⟩
  intro x hx
  obtain ⟨w,hw,hle,hwv⟩ := vertex_of_dominating_objective_value a b full q B hb hx
  exact hle.trans (hmax ⟨w,hw,hwv⟩ (Finset.mem_univ _))

omit [Fintype I] in
theorem maximizing_face_of_positive_support (a : I → V →ₗ[ℝ] ℝ)
    (b : I → ℝ) (q : V →ₗ[ℝ] ℝ) (p x : V) (hx : HalfspaceFeasible a b x)
    (J : Finset I) (at_p : ∀ i ∈ J, a i p = b i)
    (c : J → ℝ) (c_pos : ∀ i, 0 ≤ c i) (hq : ∀ d, q d = ∑ i : J, c i * a i d) :
    q x = q p ↔ ∀ i : J, 0 < c i → a i x = b i := by
  constructor
  · intro hm i hi
    have H (j : J) : c j * a j x ≤ c j * a j p :=
      mul_le_mul_of_nonneg_left ((hx j).trans_eq (at_p j j.property).symm) (c_pos j)
    by_contra hn
    have strict := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hx i) hn) hi
    rw [← at_p i i.property] at strict
    have W : (∑ j : J, c j*a j x) < ∑ j : J,c j*a j p := by
      exact Finset.sum_lt_sum (fun j _=>H j) ⟨i,Finset.mem_univ _,strict⟩
    rw [← hq x,← hq p,hm] at W
    exact (lt_irrefl _) W
  · intro H
    rw [hq x,hq p]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 < c i
    · rw [H i h,at_p i i.property]
    · have h0 := le_antisymm (le_of_not_gt h) (c_pos i)
      rw [h0,zero_mul,zero_mul]

#print axioms vertex_of_dominating_objective_value
#print axioms bounded_objective_attains
#print axioms maximizing_face_of_positive_support
end KiwiLean.Speyer.Structure.Cells
