module

public import KiwiLean.Wave19_1Centers
public import KiwiLean.Wave19_1Coverage

@[expose] public section
namespace KiwiLean.Wave19_1
open Finset
open scoped Classical
noncomputable section
variable {H : Type*} [Group H] [Fintype H]
private def coord (i : H ⊕ H) : PairSpace H →ₗ[ℝ] ℝ where
  toFun p := i.elim p.1 p.2
  map_add' _ _ := by cases i <;> rfl
  map_smul' _ _ := by cases i <;> rfl
private def mass (k : H → H ⊕ H) : PairSpace H →ₗ[ℝ] ℝ := ∑ i, coord (k i)
omit [Group H] in
private theorem mleft (x : PairSpace H) : mass Sum.inl x = ∑ i, x.1 i := by simp [mass,coord]
omit [Group H] in
private theorem mright (x : PairSpace H) : mass Sum.inr x = ∑ i, x.2 i := by simp [mass,coord]
private def slice (k : H → H ⊕ H) (F : Finset (H ⊕ H)) := univ.filter fun i => k i ∈ F
private def full (A : Finset H) := if A.Nonempty then A else univ
private theorem full_ne (A : Finset H) : (full A).Nonempty := by
  unfold full
  split <;> simp_all
private def ctr (F : Finset (H ⊕ H)) : PairSpace H :=
  (faceCenter (full (slice Sum.inl F)), faceCenter (full (slice Sum.inr F)))
private theorem ctrspec (F : Finset (H ⊕ H)) {N : ℕ} (hn : 0 < N) (hd : Fintype.card H ∣ N) :
    ctr F ∈ productSimplex H ∧
    (∀ i, ∃ z : ℤ, (ctr F).1 i = (z : ℝ)/N) ∧ (∀ i, ∃ z : ℤ, (ctr F).2 i = (z : ℝ)/N) := by
  obtain ⟨a,b,_,c⟩ := faceCenter_spec (full_ne (slice Sum.inl F)) hn hd
  obtain ⟨d,e,_,f⟩ := faceCenter_spec (full_ne (slice Sum.inr F)) hn hd
  exact ⟨⟨b,e,a,d⟩,c,f⟩
omit [Group H] in
private theorem pos_exists (x : H → ℝ) (hn : ∀ i, 0 ≤ x i) (hp : 0 < ∑ i, x i) : ∃ i, 0 < x i := by
  by_contra! h
  simp [fun i => le_antisymm (h i) (hn i)] at hp
omit [Group H] in
private theorem product_convex : Convex ℝ (productSimplex H) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x₁,x₂,x₃,x₄⟩ := hx
  obtain ⟨y₁,y₂,y₃,y₄⟩ := hy
  refine ⟨fun i => add_nonneg (mul_nonneg ha (x₁ i)) (mul_nonneg hb (y₁ i)),
    fun i => add_nonneg (mul_nonneg ha (x₂ i)) (mul_nonneg hb (y₂ i)),?_,?_⟩
  · change ∑ i, (a*x.1 i+b*y.1 i) = 1
    simp [sum_add_distrib,← mul_sum,x₃,y₃,hab]
  · change ∑ i, (a*x.2 i+b*y.2 i) = 1
    simp [sum_add_distrib,← mul_sum,x₄,y₄,hab]

private theorem chain_space : (chainComplex (@coord H) ctr).space = productSimplex H := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,h⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    apply convexHull_min _ product_convex h
    intro v hv
    rw [← ((chainComplex_faces ..).mp hs).1.1 v hv |>.1]
    exact (ctrspec _ Fintype.card_pos (dvd_refl _)).1
  · intro hx
    obtain ⟨x₁,x₂,x₃,x₄⟩ := hx
    let V := LinearMap.ker ((mass Sum.inl - mass Sum.inr) : PairSpace H →ₗ[ℝ] ℝ)
    have memV (y : PairSpace H) : y ∈ V ↔ ∑ i, y.1 i = ∑ i, y.2 i := by
      simp [V,mleft,mright,sub_eq_zero]
    obtain ⟨s,w,hs,_,hw,hsum⟩ := cone_coverage coord ctr V (by
      intro y h
      exact Prod.ext (funext fun i => h (.inl i)) (funext fun i => h (.inr i))) (by
      intro y hy nn ne
      let F := posSupp coord y
      have bal := (memV y).mp hy
      obtain ⟨i,hi⟩ := ne
      have hp := (mem_posSupp ..).mp hi
      have p : 0 < ∑ i, y.1 i := by
        cases i with
        | inl i => exact lt_of_lt_of_le hp (single_le_sum (fun j _ => nn (.inl j)) (mem_univ i))
        | inr i => rw [bal]; exact lt_of_lt_of_le hp (single_le_sum (fun j _ => nn (.inr j)) (mem_univ i))
      have l := pos_exists y.1 (fun i => nn (.inl i)) p
      have r := pos_exists y.2 (fun i => nn (.inr i)) (bal ▸ p)
      have hl : (slice Sum.inl F).Nonempty := by obtain ⟨j,h⟩ := l; exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_posSupp ..).mpr h⟩⟩
      have hr : (slice Sum.inr F).Nonempty := by obtain ⟨j,h⟩ := r; exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_posSupp ..).mpr h⟩⟩
      obtain ⟨a,b,l,_⟩ := faceCenter_spec hl Fintype.card_pos (dvd_refl _)
      obtain ⟨d,e,r,_⟩ := faceCenter_spec hr Fintype.card_pos (dvd_refl _)
      change ctr F ∈ V ∧ (∀ i, 0 ≤ coord i (ctr F)) ∧ posSupp coord (ctr F) = F
      refine ⟨(memV _).mpr (by simp [ctr,full,hl,hr,a,d]),?_,?_⟩
      · intro i
        cases i with
        | inl i => simpa [coord,ctr,full,hl] using b i
        | inr i => simpa [coord,ctr,full,hr] using e i
      · ext i
        cases i with
        | inl i => rw [mem_posSupp]; change (0 < faceCenter (full (slice Sum.inl F)) i) ↔ _; simp only [full,hl,↓reduceIte]; exact (l i).trans (by simp [slice])
        | inr i => rw [mem_posSupp]; change (0 < faceCenter (full (slice Sum.inr F)) i) ↔ _; simp only [full,hr,↓reduceIte]; exact (r i).trans (by simp [slice]))
      x ((memV _).mpr (x₃.trans x₄.symm)) (fun i => by cases i with
        | inl i => exact x₁ i
        | inr i => exact x₂ i)
    have sw := congrArg (mass (H := H) Sum.inl) hsum
    have mv (v) (hv : v ∈ s) : mass Sum.inl v = 1 := by
      rw [mleft,← (hs.1 v hv).1]
      exact (ctrspec _ Fintype.card_pos (dvd_refl _)).1.2.2.1
    have sum : ∑ v ∈ s, w v = 1 := by
      have hh : ∑ v ∈ s, w v * mass Sum.inl v = ∑ v ∈ s, w v :=
        sum_congr rfl fun v hv => by rw [mv v hv,mul_one]
      simpa only [map_sum,map_smul,smul_eq_mul,hh,mleft x,x₃] using sw
    have ne : s.Nonempty := by by_contra! he; simp [he] at sum
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,(chainComplex_faces ..).mpr ⟨hs,ne⟩,Finset.mem_convexHull'.mpr ⟨w,hw,sum,hsum⟩⟩

private theorem full_translate (g : H) (A : Finset H) : full (translate g A) = translate g (full A) := by
  by_cases h : A.Nonempty
  · have h' : (translate g A).Nonempty := h.map
    simp [full,h,h']
  · have hz := not_nonempty_iff_eq_empty.mp h
    subst A
    ext i
    simp [full,translate]

private theorem chain_invariant (s : Finset (PairSpace H))
    (hs : s ∈ (chainComplex coord ctr).faces) (g h : H) :
    s.image (shiftPair g h) ∈ (chainComplex coord ctr).faces := by
  obtain ⟨hc,hn⟩ := (chainComplex_faces coord ctr).mp hs
  let T := shiftPair g h
  have sliceL (v : PairSpace H) : slice Sum.inl (posSupp coord (T v)) =
      translate g (slice Sum.inl (posSupp coord v)) := by ext i; simp only [slice,mem_filter,mem_univ,true_and,mem_translate,mem_posSupp]; rfl
  have sliceR (v : PairSpace H) : slice Sum.inr (posSupp coord (T v)) =
      translate h (slice Sum.inr (posSupp coord v)) := by ext i; simp only [slice,mem_filter,mem_univ,true_and,mem_translate,mem_posSupp]; rfl
  have fc (v : PairSpace H) : ctr (posSupp coord (T v)) = T (ctr (posSupp coord v)) := by
    exact Prod.ext (by change faceCenter (full (slice Sum.inl (posSupp coord (T v)))) = shift g (faceCenter (full (slice Sum.inl (posSupp coord v)))); rw [sliceL,full_translate,faceCenter_translate])
      (by change faceCenter (full (slice Sum.inr (posSupp coord (T v)))) = shift h (faceCenter (full (slice Sum.inr (posSupp coord v)))); rw [sliceR,full_translate,faceCenter_translate])
  have mono {u v : PairSpace H} (hu : posSupp coord u ⊆ posSupp coord v) :
      posSupp coord (T u) ⊆ posSupp coord (T v) := by
    intro i hi
    cases i with
    | inl i => exact (mem_posSupp coord (.inl i) (T v)).mpr ((mem_posSupp coord (.inl (g⁻¹*i)) v).mp (hu ((mem_posSupp coord (.inl (g⁻¹*i)) u).mpr ((mem_posSupp coord (.inl i) (T u)).mp hi))))
    | inr i => exact (mem_posSupp coord (.inr i) (T v)).mpr ((mem_posSupp coord (.inr (h⁻¹*i)) v).mp (hu ((mem_posSupp coord (.inr (h⁻¹*i)) u).mpr ((mem_posSupp coord (.inr i) (T u)).mp hi))))
  apply (chainComplex_faces coord ctr).mpr
  refine ⟨⟨?_,?_⟩,hn.image _⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨he,⟨i,hi⟩,hpos⟩ := hc.1 u hu
    refine ⟨(fc u).trans (congrArg T he),?_,?_⟩
    · cases i with
      | inl i => refine ⟨Sum.inl (g*i),(mem_posSupp ..).mpr ?_⟩; change 0 < u.1 (g⁻¹*(g*i)); simpa [coord] using (mem_posSupp ..).mp hi
      | inr i => refine ⟨Sum.inr (h*i),(mem_posSupp ..).mpr ?_⟩; change 0 < u.2 (h⁻¹*(h*i)); simpa [coord] using (mem_posSupp ..).mp hi
    · intro i
      cases i with
      | inl i => exact hpos (.inl (g⁻¹*i))
      | inr i => exact hpos (.inr (h⁻¹*i))
  · intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact (hc.2 a ha b hb).imp mono mono

/-- Exact ordinary denominator for the independent left-regular actions. -/
theorem ordinary_denominator_iff (N : ℕ) (hN : 0 < N) :
    (∃ K : Geometry.SimplicialComplex ℝ (PairSpace H), K.faces.Finite ∧
      K.space = productSimplex H ∧
      (∀ s ∈ K.faces, ∀ g h : H, s.image (shiftPair g h) ∈ K.faces) ∧
      ∀ s ∈ K.faces, ∀ v ∈ s, (∀ i, ∃ z : ℤ, v.1 i = (z : ℝ)/N) ∧
        (∀ i, ∃ z : ℤ, v.2 i = (z : ℝ)/N)) ↔ Fintype.card H ∣ N := by
  classical
  constructor
  · rintro ⟨K,_,hk,hi,hg⟩
    apply triangulation_denominator_necessary K (hk ▸ barycenter_in_productSimplex H) hi N hN
    intro s hs v hv
    have hh : v ∈ productSimplex H := hk ▸ Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s,hs,subset_convexHull ℝ _ hv⟩
    exact ⟨hh.2.2.1,hh.2.2.2,hg s hs v hv⟩
  · intro hd
    refine ⟨chainComplex coord ctr,?_,chain_space,chain_invariant,?_⟩
    · apply (univ.image (ctr (H := H))).powerset.finite_toSet.subset
      intro s hs
      apply mem_powerset.mpr
      intro v hv
      exact mem_image.mpr ⟨_,mem_univ _,((chainComplex_faces coord ctr).mp hs).1.1 v hv |>.1⟩
    · intro s hs v hv
      rw [← (((chainComplex_faces coord ctr).mp hs).1.1 v hv).1]
      exact (ctrspec _ hN hd).2

#print axioms ordinary_denominator_iff
end
end KiwiLean.Wave19_1
