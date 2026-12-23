import S0004FibreData
import S0004PolarizedProduct
import S0004MixedBrunn
import KiwiLean.S0004.ClusterAveraging

/-! From normalized actual polarized volume to the **physical chain assignment
sum**. Only the easy Minkowski inclusion is required, not the obstacle split.
The zero-mass case need not pass through AF. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory AFEquality
open scoped Pointwise BigOperators
noncomputable section

variable {d m : ℕ}

lemma bagMV_repeat_mono (X Y : Body d) (inc : (X : Set (Space d)) ⊆ Y)
    (m : ℕ) (T : Multiset (Body d)) (h : m+T.card=d) :
    bagMV (m • {X}+T) ≤ bagMV (m • {Y}+T) := by
  induction m generalizing T with
  | zero => simp
  | succ m ih =>
    have hs : (m • ({X} : Multiset (Body d))+T).card+1=d := by
      have H (j:ℕ) : (j • ({X} : Multiset (Body d))).card = j := by
        induction j with
        | zero => simp
        | succ j ih => rw [succ_nsmul,Multiset.card_add,ih,Multiset.card_singleton]
      rw [Multiset.card_add,H]; omega
    have H := bagMV_mono X Y (m • {X}+T) hs inc
    have HI := ih ({Y}+T) (by simp; omega)
    rw [show (m+1) • ({X} : Multiset (Body d))+T={X}+(m • {X}+T) by rw [succ_nsmul]; abel,
      show (m+1) • ({Y} : Multiset (Body d))+T=m • {Y}+({Y}+T) by rw [succ_nsmul]; abel]
    have ee : {Y}+(m • ({X} : Multiset (Body d))+T)=m • {X}+({Y}+T) := by abel
    rw [ee] at H
    exact H.trans HI

/-- Weighted geometric form needed for the Prékopa step; proved using actual
geometric-mean interpolation and positive directions, not an assumed BM. -/
lemma mixed_brunn_log (X Y : Body d) (T : Multiset (Body d)) {m : ℕ} (hm : 0<m) (h : m+T.card=d) (hd : 2≤d)
    {δ : ℝ} (hδ : 0<δ) (hcomp : (↑(δ • X) : Set (Space d)) ⊆ Y)
    {c e : ℝ} (hc : 0≤c) (he : 0≤e) (hce : c+e=1)
    (hX : 0<bagMV (m • {X}+T)) (hY : 0<bagMV (m • {Y}+T)) :
    bagMV (m • {X}+T)^c * bagMV (m • {Y}+T)^e ≤ bagMV (m • {c • X+e • Y}+T) := by
  let a := bagMV (m • {X}+T)^(m⁻¹:ℝ)
  let b := bagMV (m • {Y}+T)^(m⁻¹:ℝ)
  have ha : 0<a := Real.rpow_pos_of_pos hX _
  have hb : 0<b := Real.rpow_pos_of_pos hY _
  have ha' : a^m=bagMV (m • {X}+T) := Real.rpow_inv_natCast_pow hX.le hm.ne'
  have hb' : b^m=bagMV (m • {Y}+T) := Real.rpow_inv_natCast_pow hY.le hm.ne'
  have H := mixed_brunn_power X Y T h hd hδ hcomp ha hb hc he ha'.le hb'.le
  have hw := Real.geom_mean_le_arith_mean2_weighted hc he ha.le hb.le hce
  have power := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _)) hw m
  rw [mul_pow,Real.rpow_pow_comm ha.le,Real.rpow_pow_comm hb.le,ha',hb'] at power
  exact power.trans H

private lemma coe_list_replicate_eq_nsmul {α : Type*} (X : α) (m : ℕ) :
    ((List.replicate m X : List α) : Multiset α) = m • {X} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,succ_nsmul,add_comm]
    change {X}+((List.replicate m X : List α) : Multiset α) = _
    rw [ih]

lemma bagMV_append_const (X : Body (m+m)) (Q : Fin m → Body (m+m)) :
    bagMV (m • {X}+((List.ofFn Q : List _) : Multiset _)) = mixedVolume (Fin.append (fun _ : Fin m => X) Q) := by
  rw [← bagMV_ofFn,List.ofFn_fin_append,List.ofFn_const,← Multiset.coe_add,coe_list_replicate_eq_nsmul]

def boxFactor (m : ℕ) : ℝ := (m.factorial:ℝ) / (m+m).factorial

lemma boxFactor_pos (m : ℕ) : 0<boxFactor m := by unfold boxFactor; positivity

lemma chain_bagMV_exact (x : ℕ → ℝ) (hx : StrictMono x) (U V : Fin m → ℝ)
    (hU₀ : ∀ i, 0≤U i) (hV₀ : ∀ i, 0≤V i) (hU : ConcaveChain x U) (hV : ConcaveChain x V) :
    bagMV (m • {doubleBody (piPolygonalBody x hx U hU₀) (piPolygonalBody x hx V hV₀)}+
      ((List.ofFn (coordinateSquare m) : List _) : Multiset _)) = boxFactor m * assignmentMass x U V := by
  rw [bagMV_append_const]
  have H := chain_assignments_as_actual_mixedVolume x hx U V hU₀ hV₀ hU hV
  unfold boxFactor assignmentMass
  field_simp [Nat.factorial_ne_zero] at H ⊢
  linarith

lemma chain_blend_mem (x : ℕ → ℝ) (hx : StrictMono x) {U W y z : Fin m → ℝ}
    {c e :ℝ} (hc : 0≤c) (he :0≤e) (hy : y ∈ PolygonalPoly x U) (hz : z ∈ PolygonalPoly x W) :
    c • y+e • z ∈ PolygonalPoly x (c • U+e • W) := by
  rw [polygonalPoly_eq hx] at *
  intro i
  obtain ⟨hy0,hyu,hyc⟩ := hy i
  obtain ⟨hz0,hzu,hzc⟩ := hz i
  refine ⟨add_nonneg (mul_nonneg hc hy0) (mul_nonneg he hz0),
    add_le_add (mul_le_mul_of_nonneg_left hyu hc) (mul_le_mul_of_nonneg_left hzu he),?_⟩
  rw [neighbor_add,neighbor_smul,neighbor_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hyc hc) (mul_le_mul_of_nonneg_left hzc he)

lemma chain_blend_concave (x : ℕ → ℝ) (hx : StrictMono x) {U W : Fin m → ℝ}
    {c e :ℝ} (hc : 0≤c) (he :0≤e) (hU : ConcaveChain x U) (hW : ConcaveChain x W) :
    ConcaveChain x (c • U+e • W) := by
  rw [chain_concave_iff_neighbor hx] at *
  intro i
  rw [neighbor_add,neighbor_smul,neighbor_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hU i) hc) (mul_le_mul_of_nonneg_left (hW i) he)

/-- A common positive scalar fits both ceiling pairs (the product-body
containment used in mixed-row interpolation). -/
lemma paired_ceiling_scale (U V U' V' : Fin m → ℝ) (hU : ∀i,0≤U i) (hV :∀i,0≤V i)
    (hU' : ∀i,0<U' i) (hV' :∀i,0<V' i) : ∃δ:ℝ,0<δ ∧ (∀i,δ*U i≤U' i) ∧ (∀i,δ*V i≤V' i) := by
  obtain ⟨a,ha,H⟩ := exists_positive_common_scale U U' hU hU'
  obtain ⟨b,hb,J⟩ := exists_positive_common_scale V V' hV hV'
  refine ⟨min a b,lt_min ha hb,fun i => ?_,fun i => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hU i)).trans (by simpa only [mul_comm] using (H i).le)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hV i)).trans (by simpa only [mul_comm] using (J i).le)

/-- At fixed knots, the true complementary-assignment mass is jointly
log-concave on strictly positive concave upper/lower ceilings. All geometric
quantities and normalizations are computed, and no AF, projection, or volume
identity is left to the caller. This is the precise precursor to marginalizing
the two endpoint heights on their open rectangle. -/
theorem assignmentMass_logconcave (x : ℕ → ℝ) (hx : StrictMono x) (hm : 0<m)
    (U V U' V' : Fin m → ℝ) (hU₀ : ∀i,0<U i) (hV₀ : ∀i,0<V i) (hU'₀ : ∀i,0<U' i) (hV'₀ : ∀i,0<V' i)
    (hU : ConcaveChain x U) (hV : ConcaveChain x V) (hU' : ConcaveChain x U') (hV' : ConcaveChain x V')
    {c e :ℝ} (hc : 0<c) (he :0<e) (hce : c+e=1) :
    assignmentMass x U V^c * assignmentMass x U' V'^e ≤ assignmentMass x (c • U+e • U') (c • V+e • V') := by
  let W := c • U+e • U'
  let H := c • V+e • V'
  have hW (i) : 0≤W i := add_nonneg (mul_nonneg hc.le (hU₀ i).le) (mul_nonneg he.le (hU'₀ i).le)
  have hH (i) : 0≤H i := add_nonneg (mul_nonneg hc.le (hV₀ i).le) (mul_nonneg he.le (hV'₀ i).le)
  let X := doubleBody (piPolygonalBody x hx U (fun i => (hU₀ i).le)) (piPolygonalBody x hx V (fun i => (hV₀ i).le))
  let Y := doubleBody (piPolygonalBody x hx U' (fun i => (hU'₀ i).le)) (piPolygonalBody x hx V' (fun i => (hV'₀ i).le))
  let Z := doubleBody (piPolygonalBody x hx W hW) (piPolygonalBody x hx H hH)
  let T : Multiset (Body (m+m)) := (List.ofFn (coordinateSquare m) : List _)
  have hcard : m+T.card=m+m := by simp [T]
  have hMX : bagMV (m • {X}+T) = boxFactor m * assignmentMass x U V := chain_bagMV_exact x hx U V _ _ hU hV
  have hMY : bagMV (m • {Y}+T) = boxFactor m * assignmentMass x U' V' := chain_bagMV_exact x hx U' V' _ _ hU' hV'
  have hMZ : bagMV (m • {Z}+T) = boxFactor m * assignmentMass x W H := chain_bagMV_exact x hx W H _ _
    (chain_blend_concave x hx hc.le he.le hU hU') (chain_blend_concave x hx hc.le he.le hV hV')
  obtain ⟨δ,hδ,ds,dt⟩ := paired_ceiling_scale U V U' V' (fun i => (hU₀ i).le) (fun i => (hV₀ i).le) hU'₀ hV'₀
  have dom : (↑(δ • X) : Set (Space (m+m))) ⊆ (Y : Set (Space (m+m))) := by
    rintro z ⟨w,⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩,rfl⟩
    refine ⟨⟨δ • y,δ • v⟩,⟨?_,?_⟩,(doubleCoords m).map_smul δ (y,v)⟩
    · change y ∈ PolygonalPoly x U at hy
      change δ • y ∈ PolygonalPoly x U'
      apply polygonalPoly_mono x ds
      rw [polygonalPoly_eq hx] at hy ⊢
      exact smul_mem_chainPoly _ hδ.le hy
    · change v ∈ PolygonalPoly x V at hv
      change δ • v ∈ PolygonalPoly x V'
      apply polygonalPoly_mono x dt
      rw [polygonalPoly_eq hx] at hv ⊢
      exact smul_mem_chainPoly _ hδ.le hv
  have inc : (↑(c • X + e • Y) : Set (Space (m+m))) ⊆ (Z : Set (Space (m+m))) := by
    rintro z ⟨_,⟨_,⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩,rfl⟩,_,⟨_,⟨⟨y',v'⟩,⟨hy',hv'⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨⟨c • y+e • y',c • v+e • v'⟩,
      ⟨chain_blend_mem x hx hc.le he.le hy hy',chain_blend_mem x hx hc.le he.le hv hv'⟩,?_⟩
    change doubleCoords m (c • (y,v)+e • (y',v')) = _
    rw [map_add,map_smul,map_smul]
  have h₀ := assignmentMass_nonneg x U V
  have h₁ := assignmentMass_nonneg x U' V'
  rcases h₀.eq_or_lt with h₀ | p₀
  · rw [← h₀,Real.zero_rpow hc.ne',zero_mul]; exact assignmentMass_nonneg ..
  rcases h₁.eq_or_lt with h₁ | p₁
  · rw [← h₁,Real.zero_rpow he.ne',mul_zero]; exact assignmentMass_nonneg ..
  have Hlog := mixed_brunn_log X Y T hm hcard (by omega) hδ dom hc.le he.le hce
    (by rw [hMX]; exact mul_pos (boxFactor_pos _) p₀) (by rw [hMY]; exact mul_pos (boxFactor_pos _) p₁)
  have HH := Hlog.trans (bagMV_repeat_mono _ _ inc m T hcard)
  rw [hMX,hMY,hMZ,Real.mul_rpow (boxFactor_pos m).le p₀.le,Real.mul_rpow (boxFactor_pos m).le p₁.le] at HH
  have scal : boxFactor m^c * boxFactor m^e = boxFactor m := by rw [← Real.rpow_add (boxFactor_pos m),hce,Real.rpow_one]
  apply (mul_le_mul_iff_right₀ (boxFactor_pos m)).mp
  change boxFactor m*(assignmentMass x U V^c*assignmentMass x U' V'^e) ≤ boxFactor m*assignmentMass x W H
  calc
    _ = (boxFactor m^c * assignmentMass x U V^c)*(boxFactor m^e * assignmentMass x U' V'^e) := by rw [mul_mul_mul_comm,scal]
    _ ≤ _ := HH

#print axioms assignmentMass_logconcave
end
end KiwiLean.S0004
