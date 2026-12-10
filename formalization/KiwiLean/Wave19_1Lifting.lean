module
public import KiwiLean.Wave19_1Denominator

@[expose] public section
namespace KiwiLean.Wave19_1
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
def coordinateCost (q w : I → ℝ) := ∑ i, q i * w i

/-- On a chain of coordinate supports choose a price per coordinate. Each
center pays the target price exactly on the chain and strictly more elsewhere. -/
theorem rank_prices (W : Finset I → I → ℝ) (M B : ℝ) (hM : 1 ≤ M) (hB : 2*M < B)
    (valid : Finset I → Prop)
    (nn : ∀ F, valid F → ∀ i, 0 ≤ W F i)
    (unit : ∀ F, valid F → ∀ i ∈ F, 1 ≤ W F i)
    (off : ∀ F, valid F → ∀ i ∉ F, W F i = 0)
    (mass : ∀ F, valid F → ∑ i, W F i ≤ M)
    (nonempty : ∀ F, valid F → F.Nonempty)
    (s : Finset (Finset I)) (hs : ∀ F ∈ s, valid F)
    (chain : ∀ F ∈ s, ∀ G ∈ s, F ⊆ G ∨ G ⊆ F) :
    ∃ q : I → ℝ, ∀ F, valid F →
      B^F.card ≤ coordinateCost q (W F) ∧ (coordinateCost q (W F) = B^F.card ↔ F ∈ s) := by
  classical
  have b1 : 1 ≤ B := by linarith
  have bp : 0 < B := by linarith
  have bound (F G : Finset I) (hlt : F.card < G.card) :
      2*M*B^F.card < B^G.card := by
    calc
      _ < B * B^F.card := mul_lt_mul_of_pos_right hB (pow_pos bp _)
      _ = B^(F.card+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := pow_le_pow_right₀ b1 hlt
  have aux (t : Finset (Finset I)) (ht : t ⊆ s) :
      ∃ (U : Finset I) (q : I → ℝ), (∀ F ∈ t, F ⊆ U) ∧
        (∀ i, 0 ≤ q i ∧ q i ≤ B^U.card) ∧
        (∀ F, valid F → F ⊆ U → B^F.card ≤ coordinateCost q (W F) ∧
          (coordinateCost q (W F) = B^F.card ↔ F ∈ t)) ∧ (U ∈ t ∨ U = ∅) := by
    induction t using Finset.strongInduction with
    | H t ih =>
    by_cases hn : t.Nonempty
    · obtain ⟨G,hG,hmax⟩ := exists_max_image t card hn
      have sub (F) (hF : F ∈ t) : F ⊆ G := by
        rcases chain F (ht hF) G (ht hG) with h | h
        · exact h
        · exact (eq_of_subset_of_card_le h (hmax _ hF)).ge
      obtain ⟨U,q,hu,hq,hold,top⟩ := ih (t.erase G) (erase_ssubset hG) ((erase_subset _ _).trans ht)
      have good := hs G (ht hG)
      have strict : U ⊂ G := by
        rcases top with h | rfl
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨sub _ (mem_of_mem_erase h),ne_of_mem_erase h⟩
        · exact empty_ssubset.mpr (nonempty G good)
      let D := G \ U
      let fresh := ∑ i ∈ D, W G i
      let old := coordinateCost q (W G)
      have f1 : 1 ≤ fresh := by
        obtain ⟨i,hi⟩ := sdiff_nonempty.mpr strict.not_ge
        exact (unit G good i (mem_sdiff.mp hi).1).trans (single_le_sum (fun j _ => nn G good j) hi)
      have fM : fresh ≤ M := (sum_le_univ_sum_of_nonneg (fun i => nn G good i)).trans (mass G good)
      have old0 : 0 ≤ old := sum_nonneg fun i _ => mul_nonneg (hq i).1 (nn G good i)
      have oldM : old ≤ B^U.card * M := calc
        _ ≤ ∑ i, B^U.card * W G i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq i).2 (nn G good i)
        _ = _ := (mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (mass G good) (pow_pos bp _).le
      let d := (B^G.card-old)/fresh
      have df : d*fresh = B^G.card-old := div_mul_cancel₀ _ (by linarith)
      have dpos : 0 < d := by
        apply div_pos _ (by linarith)
        have := bound U G (card_lt_card strict)
        nlinarith [pow_pos bp U.card]
      let p (i : I) := q i + if i ∈ D then d else 0
      have evalP (F) : coordinateCost p (W F) = coordinateCost q (W F) + d * ∑ i ∈ D, W F i := by
        simp [p,coordinateCost,add_mul,sum_add_distrib,ite_mul,mul_sum]
      refine ⟨G,p,sub,?_,?_,Or.inl hG⟩
      · intro i
        have := bound U G (card_lt_card strict)
        have hd : d ≤ B^G.card-old := by nlinarith
        by_cases hi : i ∈ D
        · -- A fresh coordinate contributes its old price to the old cost.
          have hprev : q i ≤ old := by
            exact le_trans (by simpa using mul_le_mul_of_nonneg_left (unit G good i (mem_sdiff.mp hi).1) (hq i).1)
              (single_le_sum (fun j _ => mul_nonneg (hq j).1 (nn G good j)) (mem_univ i))
          simp [p,hi]; constructor <;> linarith [(hq i).1]
        · simpa [p,hi] using And.intro (hq i).1 ((hq i).2.trans (pow_le_pow_right₀ b1 (card_le_card strict.le)))
      · intro F hF hFG
        by_cases eq : F = G
        · subst F
          rw [evalP]
          change _ ≤ old+d*fresh ∧ (old+d*fresh = _ ↔ _)
          rw [df]; simp [hG]
        by_cases inside : F ⊆ U
        · have hz : ∑ i ∈ D, W F i = 0 := sum_eq_zero fun i hi => off F hF i (fun h => (mem_sdiff.mp hi).2 (inside h))
          simpa [evalP,hz,eq] using hold F hF inside
        obtain ⟨i,hi,hu'⟩ := not_subset.mp inside
        have ff : 1 ≤ ∑ j ∈ D, W F j := (unit F hF i hi).trans (single_le_sum (fun j _ => nn F hF j) (mem_sdiff.mpr ⟨hFG hi,hu'⟩))
        have large := bound F G (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hFG,eq⟩))
        have both := bound U G (card_lt_card strict)
        have dm : B^F.card < d := by
          by_contra! h
          nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ fresh),
            mul_le_mul_of_nonneg_left fM (pow_pos bp F.card).le]
        have c0 : 0 ≤ coordinateCost q (W F) := sum_nonneg fun j _ => mul_nonneg (hq j).1 (nn F hF j)
        have lt : B^F.card < coordinateCost p (W F) := by rw [evalP]; nlinarith [mul_le_mul_of_nonneg_left ff dpos.le]
        exact ⟨lt.le,iff_of_false lt.ne' (fun h => inside (hu F (mem_erase.mpr ⟨eq,h⟩)))⟩
    · refine ⟨∅,0,by simp_all,fun i => by simp,?_,Or.inr rfl⟩
      intro F hF h
      exact False.elim ((nonempty F hF).ne_empty (subset_empty.mp h))
  obtain ⟨U,q,hu,hq,hold,_⟩ := aux s Subset.rfl
  let z := B^(Fintype.card I)+1
  let p (i : I) := if i ∈ U then q i else z
  refine ⟨p,fun F hF => ?_⟩
  by_cases h : F ⊆ U
  · have eq : coordinateCost p (W F) = coordinateCost q (W F) := sum_congr rfl fun i _ => by
      by_cases hi : i ∈ U
      · simp [p,hi]
      · simp [p,hi,off F hF i (fun hm => hi (h hm))]
    simpa [eq] using hold F hF h
  obtain ⟨i,hi,hU⟩ := not_subset.mp h
  have p0 (j) : 0 ≤ p j := by simp only [p]; split <;> first | exact (hq _).1 | positivity
  have iz : p i = z := by simp [p,hU]
  have lt : B^F.card < coordinateCost p (W F) := calc
    _ ≤ B^(Fintype.card I) := pow_le_pow_right₀ b1 (card_le_univ _)
    _ < z := by unfold z; linarith
    _ ≤ p i * W F i := by rw [← iz]; simpa using mul_le_mul_of_nonneg_left (unit F hF i hi) (p0 i)
    _ ≤ _ := single_le_sum (fun j _ => mul_nonneg (p0 j) (nn F hF j)) (mem_univ i)
  exact ⟨lt.le,iff_of_false lt.ne' (fun hm => h (hu F hm))⟩

#print axioms rank_prices

variable {H : Type*} [Group H] [Fintype H]

def rankHeight (B : ℝ) (v : PairSpace H) := -(B^(posSupp coord v).card)

/-- Every simplex, including every maximal simplex, is cut out exactly by a
lower supporting plane of the same rank-dependent lifting of all vertices. -/
theorem rankHeight_supports (B : ℝ) (hb : 4*(Fintype.card H : ℝ) < B)
    (s : Finset (PairSpace H)) (hs : s ∈ (chainComplex coord ctr).faces) :
    ∃ L : PairSpace H →ₗ[ℝ] ℝ, ∀ v ∈ (chainComplex coord ctr).vertices,
      L v ≤ rankHeight B v ∧ (L v = rankHeight B v ↔ v ∈ s) := by
  classical
  let m : ℝ := Fintype.card H
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := H)
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ Fintype.card H from Fintype.card_pos)
  let W (F : Finset (H ⊕ H)) (i : H ⊕ H) := m * coord i (ctr F)
  let valid (F : Finset (H ⊕ H)) := posSupp coord (ctr F) = F ∧ F.Nonempty
  have cs (F : Finset (H ⊕ H)) := ctrspec F Fintype.card_pos (dvd_refl _)
  have nn F (_ : valid F) (i) : 0 ≤ W F i := by
    apply mul_nonneg hm.le
    cases i with
    | inl i => exact (cs F).1.1 i
    | inr i => exact (cs F).1.2.1 i
  have grid F (i : H ⊕ H) : ∃ z : ℤ, W F i = z := by
    have eq : ∃ z : ℤ, coord i (ctr F) = z/m := by
      cases i with
      | inl i => exact (cs F).2.1 i
      | inr i => exact (cs F).2.2 i
    obtain ⟨z,h⟩ := eq
    exact ⟨z,by unfold W; rw [h,mul_comm,div_mul_cancel₀ _ hm.ne']⟩
  have unit F (h : valid F) i (hi : i ∈ F) : 1 ≤ W F i := by
    have hi' : i ∈ posSupp coord (ctr F) := h.1.symm ▸ hi
    have hp := mul_pos hm ((mem_posSupp coord i (ctr F)).mp hi')
    obtain ⟨z,hz⟩ := grid F i
    change 0 < W F i at hp
    rw [hz] at hp ⊢
    have zz : (0 : ℤ) < z := by exact_mod_cast hp
    exact_mod_cast (show (1 : ℤ) ≤ z from zz)
  have vanish F (h : valid F) i (hi : i ∉ F) : W F i = 0 := by
    apply le_antisymm _ (nn F h i)
    apply mul_nonpos_of_nonneg_of_nonpos hm.le
    exact le_of_not_gt fun hpos => hi (h.1 ▸ (mem_posSupp ..).mpr hpos)
  have mass F (_ : valid F) : ∑ i, W F i ≤ 2*m := by
    rw [Fintype.sum_sum_type]
    change ∑ i, m * (ctr F).1 i + ∑ i, m * (ctr F).2 i ≤ _
    rw [← mul_sum,← mul_sum,(cs F).1.2.2.1,(cs F).1.2.2.2]; linarith
  have ch := ((chainComplex_faces coord ctr).mp hs).1
  let t := s.image (posSupp coord)
  have good F (hF : F ∈ t) : valid F := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hF
    exact ⟨by rw [(ch.1 v hv).1],(ch.1 v hv).2.1⟩
  obtain ⟨q,hq⟩ := rank_prices W (2*m) B (by linarith) (by change 4*m < B at hb; linarith)
    valid nn unit vanish mass (fun _ h => h.2) t good (by
      rintro _ h _ h'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
      exact ch.2 v hv u hu)
  let L : PairSpace H →ₗ[ℝ] ℝ := -(∑ i, (q i * m) • coord i)
  refine ⟨L,fun v hv => ?_⟩
  have singleton := ((chainComplex_faces coord ctr).mp hv).1.1 v (mem_singleton_self v)
  let F := posSupp coord v
  have cv : ctr F = v := singleton.1
  have hf : valid F := ⟨by rw [cv],singleton.2.1⟩
  have eq : L v = -coordinateCost q (W F) := by
    simp [L,coordinateCost,W,cv,mul_assoc]
  have belongs : F ∈ t ↔ v ∈ s := by
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := mem_image.mp h
      rwa [← cv,← he,(ch.1 u hu).1]
    · intro h
      exact mem_image_of_mem _ h
  obtain ⟨ha,he⟩ := hq F hf
  change L v ≤ -(B^F.card) ∧ (L v = -(B^F.card) ↔ _)
  rw [eq,neg_le_neg_iff,neg_inj,he,belongs]
  exact ⟨ha,Iff.rfl⟩

#print axioms rankHeight_supports

/-- The nonempty lower exposed vertex sets of the lifted configuration
are exactly the faces of the triangulation. The scalar intercept allows
all nonvertical supporting hyperplanes. -/
theorem rankHeight_lower_faces (B : ℝ) (hb : 4*(Fintype.card H : ℝ) < B)
    (t : Finset (PairSpace H)) :
    t ∈ (chainComplex coord ctr).faces ↔ t.Nonempty ∧
      (∀ v ∈ t, v ∈ (chainComplex coord ctr).vertices) ∧
      ∃ (L : PairSpace H →ₗ[ℝ] ℝ) (b : ℝ), ∀ v ∈ (chainComplex coord ctr).vertices,
        L v + b ≤ rankHeight B v ∧ (L v + b = rankHeight B v ↔ v ∈ t) := by
  classical
  let K := chainComplex (@coord H) ctr
  have vertex {u : Finset (PairSpace H)} (h : u ∈ K.faces) v (hv : v ∈ u) :
      v ∈ K.vertices := K.down_closed h (singleton_subset_iff.mpr hv) (singleton_nonempty _)
  constructor
  · intro ht
    obtain ⟨L,hL⟩ := rankHeight_supports B hb t ht
    exact ⟨K.nonempty_of_mem_faces ht,vertex ht,L,0,by simpa using hL⟩
  · rintro ⟨ht,hv,L,b,hL⟩
    let a : ℝ := (t.card : ℝ)⁻¹
    have apos : 0 < a := inv_pos.mpr (by exact_mod_cast ht.card_pos)
    have asum : ∑ _ ∈ t, a = 1 := by simp [a,ht.ne_empty]
    let x := ∑ v ∈ t, a • v
    have hx : x ∈ convexHull ℝ (t : Set (PairSpace H)) :=
      Finset.mem_convexHull'.mpr ⟨fun _ => a,fun _ _ => apos.le,asum,rfl⟩
    have cover : x ∈ K.space := by
      rw [chain_space]
      apply convexHull_min _ (show Convex ℝ (productSimplex H) from product_convex) hx
      intro v h
      rw [← chain_space]
      exact K.vertices_subset_space (hv v h)
    obtain ⟨s,hs,hx'⟩ := Geometry.SimplicialComplex.mem_space_iff.mp cover
    obtain ⟨w,hw,sw,wx⟩ := Finset.mem_convexHull'.mp hx'
    obtain ⟨P,hP⟩ := rankHeight_supports B hb s hs
    have le (v) (h : v ∈ s) : L v + b ≤ P v := by
      rw [((hP v (vertex hs v h)).2.mpr h)]
      exact (hL v (vertex hs v h)).1
    have lx : L x + b ≤ P x := calc
      _ = ∑ v ∈ s, w v * (L v + b) := by simp [← wx,map_sum,map_smul,mul_add,sum_add_distrib,← sum_mul,sw]
      _ ≤ ∑ v ∈ s, w v * P v := sum_le_sum fun v h => mul_le_mul_of_nonneg_left (le v h) (hw v h)
      _ = P x := by simp [← wx,map_sum,map_smul]
    have onT v (h : v ∈ t) : P v ≤ L v + b := by
      rw [(hL v (hv v h)).2.mpr h]
      exact (hP v (hv v h)).1
    have sx : ∑ v ∈ t, a * (L v + b - P v) ≤ 0 := by
      have hh : ∑ v ∈ t, a * (L v + b - P v) = L x + b - P x := by
        simp [x,map_sum,map_smul,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,a,ht.ne_empty]
      linarith
    apply K.down_closed hs _ ht
    intro v h
    have one := single_le_sum (s := t) (f := fun u => a * (L u+b-P u))
      (fun u hu => mul_nonneg apos.le (sub_nonneg.mpr (onT u hu))) h
    have eq : P v = L v + b := by nlinarith [onT v h]
    exact (hP v (hv v h)).2.mp (eq.trans ((hL v (hv v h)).2.mpr h))

#print axioms rankHeight_lower_faces

/-- Intersecting the lifted polytope with a supporting hyperplane selects
exactly the convex hull of its vertices on the hyperplane. -/
theorem hull_supporting_slice {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Finset E) (D : E →ₗ[ℝ] ℝ) (b : ℝ) (hd : ∀ v ∈ V, b ≤ D v) :
    convexHull ℝ (V : Set E) ∩ {v | D v = b} =
      convexHull ℝ ((V.filter fun v => D v = b : Finset E) : Set E) := by
  classical
  ext x
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨w,hn,hs,hw⟩ := Finset.mem_convexHull'.mp hx
    have zero : ∑ v ∈ V, w v * (D v - b) = 0 := by
      have hh := congrArg D hw
      change D x = b at he
      simp only [map_sum,map_smul,smul_eq_mul] at hh
      simp [mul_sub,sum_sub_distrib,← sum_mul,hs,hh,he]
    have vanish v (hv : v ∈ V) (hne : D v ≠ b) : w v = 0 := by
      have le := single_le_sum (s := V) (f := fun u => w u * (D u-b))
        (fun u hu => mul_nonneg (hn u hu) (sub_nonneg.mpr (hd u hu))) hv
      rw [zero] at le
      have pos := sub_pos.mpr (lt_of_le_of_ne (hd v hv) (Ne.symm hne))
      exact le_antisymm (nonpos_of_mul_nonpos_left le pos) (hn v hv)
    apply Finset.mem_convexHull'.mpr
    refine ⟨w,fun v hv => hn v (mem_filter.mp hv).1,?_,?_⟩
    · rw [← hs]
      exact sum_subset (filter_subset _ _) fun i hi hn => vanish i hi (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    · rw [← hw]
      exact sum_subset (filter_subset _ _) fun i hi hn => by
        rw [vanish i hi (fun h => hn (mem_filter.mpr ⟨hi,h⟩)),zero_smul]
  · intro hx
    obtain ⟨w,_,hs,hw⟩ := Finset.mem_convexHull'.mp hx
    refine ⟨convexHull_mono (Finset.coe_subset.mpr (filter_subset _ _)) hx,?_⟩
    change D x = b
    rw [← hw,map_sum]
    simp only [map_smul,smul_eq_mul]
    calc
      _ = ∑ v ∈ V.filter (fun v => D v = b), w v * b := sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
      _ = b := by rw [← sum_mul,hs,one_mul]

#print axioms hull_supporting_slice

def centerVertices (H : Type*) [Group H] [Fintype H] : Finset (PairSpace H) :=
  (univ.image ctr).filter fun v => v ∈ (chainComplex coord ctr).vertices

@[simp] theorem mem_centerVertices (v : PairSpace H) :
    v ∈ centerVertices H ↔ v ∈ (chainComplex coord ctr).vertices := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    have hc := ((chainComplex_faces coord ctr).mp h).1.1 v (mem_singleton_self v)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,hc.1⟩,h⟩

/-- Each simplex is the projection of an actual lower supporting slice of
the convex hull of all lifted centers. -/
theorem rankHeight_projected_face (B : ℝ) (hb : 4*(Fintype.card H : ℝ) < B)
    (s : Finset (PairSpace H)) (hs : s ∈ (chainComplex coord ctr).faces) :
    let V := (centerVertices H).image (fun v => (v,rankHeight B v))
    ∃ L : PairSpace H →ₗ[ℝ] ℝ,
      (∀ p ∈ V, L p.1 ≤ p.2) ∧
      Prod.fst '' (convexHull ℝ (V : Set (PairSpace H × ℝ)) ∩ {p | L p.1 = p.2}) =
        convexHull ℝ (s : Set (PairSpace H)) := by
  classical
  intro V
  obtain ⟨L,hL⟩ := rankHeight_supports B hb s hs
  have lower (p) (hp : p ∈ V) : L p.1 ≤ p.2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact (hL v (mem_centerVertices v |>.mp hv)).1
  let D : (PairSpace H × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _ - L.comp (LinearMap.fst ℝ _ _)
  have diff (p : PairSpace H × ℝ) : D p = p.2 - L p.1 := rfl
  have slice := hull_supporting_slice V D 0 (fun p hp => by rw [diff]; exact sub_nonneg.mpr (lower p hp))
  have plane : {p : PairSpace H × ℝ | L p.1 = p.2} = {p | D p = 0} := by
    ext p
    change (L p.1 = p.2) ↔ (p.2 - L p.1 = 0)
    rw [sub_eq_zero,eq_comm]
  refine ⟨L,lower,?_⟩
  rw [plane,slice]
  change (LinearMap.fst ℝ (PairSpace H) ℝ) '' _ = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext v
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hp' : p ∈ V.filter (fun z => D z = 0) := hp
    obtain ⟨hpV,he⟩ := mem_filter.mp hp'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hpV
    exact (hL v ((mem_centerVertices v).mp hv)).2.mp (sub_eq_zero.mp he).symm
  · intro hv
    have hx : v ∈ (chainComplex coord ctr).vertices :=
      (chainComplex coord ctr).down_closed hs (singleton_subset_iff.mpr hv) (singleton_nonempty _)
    refine ⟨(v,rankHeight B v),mem_filter.mpr ⟨mem_image_of_mem _ ((mem_centerVertices v).mpr hx),?_⟩,rfl⟩
    exact sub_eq_zero.mpr ((hL v hx).2.mpr hv).symm

#print axioms rankHeight_projected_face

/-- Regularity expressed by one height function whose nonempty lower exposed
vertex sets are precisely the simplices of the triangulation. -/
def RegularByLifting (K : Geometry.SimplicialComplex ℝ (PairSpace H)) : Prop :=
  ∃ h : PairSpace H → ℝ, ∀ t : Finset (PairSpace H),
    t ∈ K.faces ↔ t.Nonempty ∧ (∀ v ∈ t, v ∈ K.vertices) ∧
      ∃ (L : PairSpace H →ₗ[ℝ] ℝ) (b : ℝ), ∀ v ∈ K.vertices,
        L v + b ≤ h v ∧ (L v + b = h v ↔ v ∈ t)

/-- Exact denominator with regularity, for the two independent regular actions. -/
theorem regular_denominator_iff (N : ℕ) (hN : 0 < N) :
    (∃ K : Geometry.SimplicialComplex ℝ (PairSpace H), RegularByLifting K ∧ K.faces.Finite ∧
      K.space = productSimplex H ∧
      (∀ s ∈ K.faces, ∀ g h : H, s.image (shiftPair g h) ∈ K.faces) ∧
      ∀ s ∈ K.faces, ∀ v ∈ s, (∀ i, ∃ z : ℤ, v.1 i = (z : ℝ)/N) ∧
        (∀ i, ∃ z : ℤ, v.2 i = (z : ℝ)/N)) ↔ Fintype.card H ∣ N := by
  classical
  constructor
  · rintro ⟨K,_,hk⟩
    exact (ordinary_denominator_iff N hN).mp ⟨K,hk⟩
  · intro hd
    let B : ℝ := 4 * (Fintype.card H : ℝ) + 1
    refine ⟨chainComplex coord ctr,⟨rankHeight B,rankHeight_lower_faces B (by dsimp [B]; linarith)⟩,
      ?_,chain_space,chain_invariant,?_⟩
    · apply (centerVertices H).powerset.finite_toSet.subset
      intro s hs
      apply mem_powerset.mpr
      intro v hv
      apply (mem_centerVertices v).mpr
      exact (chainComplex coord ctr).down_closed hs (singleton_subset_iff.mpr hv) (singleton_nonempty _)
    · intro s hs v hv
      rw [← (((chainComplex_faces coord ctr).mp hs).1.1 v hv).1]
      exact (ctrspec _ hN hd).2

#print axioms regular_denominator_iff
end
end KiwiLean.Wave19_1
