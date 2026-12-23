import PhysicalIntegral
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! True chord profiles derived from a compact convex planar body. We use
Cartesian product coordinates only for slicing; section compactness and global
profile measurability follow by direct compact projection. No smoothness or
prohibitions on flat vertical end faces. -/
namespace KiwiLean.S0004.Chords
open Set Filter MeasureTheory
open scoped Topology
open KiwiLean.S0004.IID
noncomputable section

abbrev CartBody := ConvexBody (ℝ×ℝ)

def domain (K : CartBody) : Set ℝ := Prod.fst '' (K:Set (ℝ×ℝ))
def fibre (K : CartBody) (x : ℝ) : Set ℝ := {y|(x,y)∈K}
def upper (K : CartBody) (x : ℝ) : ℝ := sSup (fibre K x)
def leftEnd (K : CartBody) : ℝ := sInf (domain K)
def rightEnd (K : CartBody) : ℝ := sSup (domain K)

lemma domain_compact (K : CartBody) : IsCompact (domain K) := K.isCompact.image continuous_fst
lemma domain_nonempty (K : CartBody) : (domain K).Nonempty := K.nonempty.image _
lemma domain_convex (K : CartBody) : Convex ℝ (domain K) := K.convex.linear_image (LinearMap.fst ℝ ℝ ℝ)

lemma compact_fibre (K : CartBody) (x : ℝ) : IsCompact (fibre K x) := by
  have e : fibre K x = Prod.snd '' ((K:Set (ℝ×ℝ)) ∩ {p|p.1=x}) := by
    ext y; constructor
    · intro hy; exact ⟨(x,y),⟨hy,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hp,hu⟩,rfl⟩
      change u=x at hu
      subst x
      exact hp
  rw [e]; exact (K.isCompact.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

lemma fibre_nonempty {K : CartBody} {x : ℝ} : (fibre K x).Nonempty ↔ x∈domain K := by
  constructor
  · rintro ⟨y,hy⟩; exact ⟨(x,y),hy,rfl⟩
  · rintro ⟨⟨u,v⟩,hp,rfl⟩; exact ⟨v,hp⟩

lemma convex_fibre (K : CartBody) (x : ℝ) : Convex ℝ (fibre K x) := by
  intro a ha b hb c d hc hd hs
  have h := K.convex ha hb hc hd hs
  change (c*x+d*x,c*a+d*b)∈K at h
  change (x,c*a+d*b)∈K
  simpa only [←add_mul,hs,one_mul] using h

lemma domain_eq (K : CartBody) : domain K=Icc (leftEnd K) (rightEnd K) := by
  have C:=domain_compact K; have ne:=domain_nonempty K
  refine subset_antisymm (fun x hx=>⟨csInf_le C.bddBelow hx,le_csSup C.bddAbove hx⟩) ?_
  exact (domain_convex K).ordConnected.out (C.sInf_mem ne) (C.sSup_mem ne)

lemma upper_mem {K : CartBody} {x : ℝ} (hx : x∈domain K) : (x,upper K x)∈K :=
  (compact_fibre K x).sSup_mem (fibre_nonempty.mpr hx)

lemma le_upper {K : CartBody} {x y : ℝ} (hy : (x,y)∈K) : y≤upper K x :=
  le_csSup (compact_fibre K x).bddAbove hy

lemma upper_concave (K : CartBody) : ConcaveOn ℝ (domain K) (upper K) := by
  refine ⟨domain_convex K,fun x hx y hy a b ha hb hsum=>?_⟩
  exact le_upper (K.convex (upper_mem hx) (upper_mem hy) ha hb hsum)

/-- The superlevel set on the true projection is the horizontal projection
of a compact cap; outside that projection sSup ∅=0. -/
lemma upper_measurable (K : CartBody) : Measurable (upper K) := by
  apply measurable_of_Ici; intro t
  let E:=Prod.fst '' ((K:Set (ℝ×ℝ))∩{p | t≤p.2})
  have he : IsCompact E := (K.isCompact.inter_right (isClosed_le continuous_const continuous_snd)).image continuous_fst
  have e : (upper K) ⁻¹' Ici t=E∪(if t≤0 then (domain K)ᶜ else ∅) := by
    ext x; change t≤upper K x ↔ _
    by_cases hx:x∈domain K
    · have h : t≤upper K x ↔ x∈E := by
        constructor
        · intro ht; exact ⟨(x,upper K x),⟨upper_mem hx,ht⟩,rfl⟩
        · rintro ⟨⟨u,v⟩,⟨hp,ht⟩,rfl⟩; exact ht.trans (le_upper hp)
      by_cases ht:t≤0 <;> simp [ht,hx,h]
    · have empty : fibre K x=∅:=not_nonempty_iff_eq_empty.mp (fun h=>hx (fibre_nonempty.mp h))
      have hn : x∉E:=fun ⟨p,hp,e⟩=>hx ⟨p,hp.1,e⟩
      by_cases ht:t≤0 <;> simp [upper,empty,hx,ht,hn]
  rw [e]; split <;> simp [he.measurableSet,(domain_compact K).measurableSet]

private def flipLin : (ℝ×ℝ)→ₗ[ℝ](ℝ×ℝ) := (LinearMap.fst ℝ ℝ ℝ).prod (-(LinearMap.snd ℝ ℝ ℝ))

def flipped (K : CartBody) : CartBody :=
  ⟨flipLin '' (K:Set (ℝ×ℝ)),K.convex.linear_image flipLin,K.isCompact.image flipLin.continuous_of_finiteDimensional,K.nonempty.image _⟩

@[simp] lemma flipped_mem (K : CartBody) (x y : ℝ) : (x,y)∈flipped K ↔ (x,-y)∈K := by
  constructor
  · rintro ⟨⟨u,v⟩,hp,h⟩
    change (u,-v)=(x,y) at h
    have ex:=congrArg Prod.fst h; have ey:=congrArg Prod.snd h
    simpa [←show u=x from ex,←show -v=y from ey] using hp
  · intro hp; exact ⟨(x,-y),hp,by simp [flipLin]⟩

@[simp] lemma domain_flip (K : CartBody) : domain (flipped K)=domain K := by
  ext x; rw [←fibre_nonempty,←fibre_nonempty]; constructor
  · rintro ⟨y,hy⟩; exact ⟨-y,(flipped_mem K x y).mp hy⟩
  · rintro ⟨y,hy⟩; exact ⟨-y,(flipped_mem K x (-y)).mpr (by simpa only [neg_neg] using (show (x,y)∈K from hy))⟩

def negLower (K : CartBody) := upper (flipped K)

lemma negLower_concave (K : CartBody) : ConcaveOn ℝ (domain K) (negLower K) := by
  simpa [negLower] using upper_concave (flipped K)

lemma negLower_measurable (K : CartBody) : Measurable (negLower K) := upper_measurable _
lemma lower_mem {K : CartBody} {x : ℝ} (hx : x∈domain K) : (x,-negLower K x)∈K :=
  (flipped_mem _ _ _).mp (upper_mem (by simpa using hx : x∈domain (flipped K)))

lemma lower_le {K : CartBody} {x y : ℝ} (hp : (x,y)∈K) : -negLower K x≤y := by
  have h:=le_upper ((flipped_mem K x (-y)).mpr (by simpa using hp)); dsimp [negLower]; linarith

lemma mem_between (K : CartBody) (x y : ℝ) : (x,y)∈K ↔ x∈domain K ∧ -negLower K x≤y ∧ y≤upper K x := by
  constructor
  · intro hp; exact ⟨⟨(x,y),hp,rfl⟩,lower_le hp,le_upper hp⟩
  · rintro ⟨hx,hy⟩; exact (convex_fibre K x).ordConnected.out (lower_mem hx) (upper_mem hx) hy

lemma slab_original (K : CartBody) : slab (domain K) (upper K) (negLower K) 1=(K:Set (ℝ×ℝ)) := by
  ext ⟨x,y⟩; apply Iff.trans ?_ (mem_between K x y).symm; change (x∈domain K ∧ _ ∧ _) ↔ _
  simp only [one_mul,midChord,halfWidth]; constructor <;> rintro ⟨hx,h1,h2⟩ <;> exact ⟨hx,by linarith,by linarith⟩

lemma width_nonnegative {K : CartBody} {x : ℝ} (hx : x∈domain K) : 0≤upper K x+negLower K x := by
  linarith [le_upper (lower_mem hx)]

/-- Positivity of a nonnegative concave function propagates from one point to
every *interior* point of its parameter interval. -/
lemma concave_positive_inside {A B : ℝ} {w : ℝ→ℝ} (hc : ConcaveOn ℝ (Icc A B) w)
    (hn : ∀u∈Icc A B,0≤w u) {z : ℝ} (hz : z∈Icc A B) (hw : 0<w z) {x : ℝ} (hx : x∈Ioo A B) : 0<w x := by
  rcases lt_trichotomy z x with hz'|he|hz'
  · let c:=(B-x)/(B-z); let d:=(x-z)/(B-z)
    have hb:0<B-z:=sub_pos.mpr (hz'.trans hx.2)
    have hc':0<c:=div_pos (sub_pos.mpr hx.2) hb; have hd:0≤d:=le_of_lt (div_pos (sub_pos.mpr hz') hb)
    have hsum:c+d=1:=by dsimp [c,d]; field_simp; ring
    have hid:c*z+d*B=x:=by dsimp [c,d]; field_simp; ring
    have h:=hc.2 hz (right_mem_Icc.mpr (hz.1.trans hz.2)) hc'.le hd hsum
    simp only [smul_eq_mul,hid] at h
    exact (add_pos_of_pos_of_nonneg (mul_pos hc' hw) (mul_nonneg hd (hn _ (right_mem_Icc.mpr (hz.1.trans hz.2))))).trans_le h
  · simpa [←he] using hw
  · let c:=(x-A)/(z-A); let d:=(z-x)/(z-A)
    have hb:0<z-A:=sub_pos.mpr (hx.1.trans hz')
    have hc':0<c:=div_pos (sub_pos.mpr hx.1) hb; have hd:0≤d:=(div_pos (sub_pos.mpr hz') hb).le
    have hsum:c+d=1:=by dsimp [c,d]; field_simp; ring
    have hid:c*z+d*A=x:=by dsimp [c,d]; field_simp; ring
    have h:=hc.2 hz (left_mem_Icc.mpr (hz.1.trans hz.2)) hc'.le hd hsum
    simp only [smul_eq_mul,hid] at h
    exact (add_pos_of_pos_of_nonneg (mul_pos hc' hw) (mul_nonneg hd (hn _ (left_mem_Icc.mpr (hz.1.trans hz.2))))).trans_le h

lemma width_positive_inside (K : CartBody) (hK : (interior (K:Set (ℝ×ℝ))).Nonempty) {x : ℝ}
    (hx : x∈Ioo (leftEnd K) (rightEnd K)) : 0 < upper K x+negLower K x := by
  obtain ⟨⟨z,v⟩,hv⟩:=hK
  obtain ⟨r,hr,hB⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  have hp:(z,v+r)∈K:= hB (by simp [Metric.mem_closedBall,Prod.dist_eq,abs_of_nonneg hr.le,hr.le])
  have hm:(z,v-r)∈K:= hB (by simp [Metric.mem_closedBall,Prod.dist_eq,abs_of_nonneg hr.le,hr.le])
  have hz : z∈domain K:=⟨(z,v),interior_subset hv,rfl⟩
  have wc : ConcaveOn ℝ (Icc (leftEnd K) (rightEnd K)) (fun t=>upper K t+negLower K t) := by
    rw [←domain_eq]; exact (upper_concave K).add (negLower_concave K)
  apply concave_positive_inside wc (z:=z) (fun u hu=>width_nonnegative (by rwa [domain_eq])) (by simpa [domain_eq] using hz) _ hx
  linarith [le_upper hp,lower_le hm]

#print axioms slab_original
#print axioms width_positive_inside
end
end KiwiLean.S0004.Chords
