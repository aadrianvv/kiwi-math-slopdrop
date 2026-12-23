# S0004: strictly checked Kiwi sources and kernel receipts

Lean 4.35.0, flags `-j1 -DwarningAsError=true --error=hasSorry`. Each source below matches its original successful compiler receipt; SHA-256 fingerprints of source, object and complete log follow. These component checks do not certify the full ellipse theorem.

## `S0004ProbChordProfiles.lean`

Source SHA-256 `dec293cbb00cec8927b87e283b6ae0e3fc252114a0e723062d37625bcc07361b`, object `26c01611ed4f5c5a8b147f1cceb2e2b21a120fc1c1563a0cb0791a01b4d36a74`, log `d5a5e01e4598168db0c3de8f53d8c7b41e3efa1fbe6a934b7bd52c9f3e06cf4a`. Strict exit 0.

Checked: `KiwiLean.S0004.Chords.slab_original`, `KiwiLean.S0004.Chords.width_positive_inside`; standard axioms only.

```lean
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
```

## `S0004QuasiconcaveLimit.lean`

Source SHA-256 `58655bb6c551b16fc579460238a50dd362d71098c5d3c8fc5937c0ca0cb6a0fd`, object `6eaf0ede442476f8e5e95471137d7d07e59edff05d0b462a08d9740b80e069fb`, log `10e9e4f06483c35da1f378ba0a48a5aa251dfaaa7feea26bfec3f92ac764257e`. Strict exit 0.

Checked: `KiwiLean.S0004.eventually_strict_comparison_of_cluster`; standard axioms only.

```lean
import KiwiLean.S0004.Strictness
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Topology.Order.Basic

/-! Passing a boundary comparison to the strictly better clustered positions.
No fixed root of the averaged profile is needed. It suffices that its upper
level sets are convex (so log concavity, including zero cases, is enough). -/
namespace KiwiLean.S0004
open Set Filter Polynomial
open scoped Polynomial Topology

lemma even_quasiconcave_bounds {v : ℝ → ℝ} (hv : QuasiconcaveOn ℝ (Icc (-1) 1) v)
    (he : ∀ t ∈ Icc (-1:ℝ) 1, v (-t)=v t) {s : ℝ} (hs : s∈Icc (-1:ℝ) 1) :
    v 1 ≤ v s ∧ v s ≤ v 0 := by
  have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hm1 : (-1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hns : -s∈Icc (-1:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  constructor
  · have H := (hv (v 1)) (x:=-1) ⟨hm1,(he 1 h1).ge⟩ (y:=1) ⟨h1,le_rfl⟩
      (a:=(1-s)/2) (b:=(1+s)/2) (by linarith [hs.2]) (by linarith [hs.1]) (by ring)
    have heq : ((1-s)/2) • (-1:ℝ) + ((1+s)/2) • (1:ℝ) = s := by simp only [smul_eq_mul]; ring
    exact heq ▸ H.2
  · have H := (hv (v s)) (x:=s) ⟨hs,le_rfl⟩ (y:=-s) ⟨hns,(he s hs).ge⟩
      (a:=(1/2:ℝ)) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    have heq : (1/2:ℝ) • s+(1/2:ℝ) • (-s) = 0 := by simp only [smul_eq_mul]; ring
    exact heq ▸ H.2

/-- The nonconstant limit polynomial forces eventual *strict* improvement for
the actual approximants. Only pointwise convergence, symmetry and quasiconcavity
are assumed; no uniformity, root positivity, or log-limit division is used. -/
theorem eventually_strict_comparison_of_cluster {α : Type*} {l : Filter α} [l.NeBot]
    (v : α → ℝ → ℝ) (P : ℝ[X]) (hnc : 0 < P.natDegree)
    (hv : ∀ᶠ a in l, QuasiconcaveOn ℝ (Icc (-1) 1) (v a))
    (he : ∀ᶠ a in l, ∀ t∈Icc (-1:ℝ) 1, v a (-t)=v a t)
    (hlim : ∀ t∈Icc (-1:ℝ) 1, Tendsto (fun a => v a t) l (𝓝 (P.eval t))) :
    ∀ᶠ a in l, v a 1 < v a 0 := by
  have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h0 : (0:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have bounds (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) : P.eval 1 ≤ P.eval t ∧ P.eval t ≤ P.eval 0 := by
    have H : ∀ᶠ a in l, v a 1 ≤ v a t ∧ v a t ≤ v a 0 := by
      filter_upwards [hv,he] with a ha He using even_quasiconcave_bounds ha He ht
    exact ⟨le_of_tendsto_of_tendsto (hlim 1 h1) (hlim t ht) (H.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto (hlim t ht) (hlim 0 h0) (H.mono fun _ h => h.2)⟩
  have hs : P.eval 1 < P.eval 0 := by
    apply lt_of_le_of_ne (bounds 1 h1).2
    intro H
    have hconst : P = C (P.eval 0) := by
      apply eq_of_infinite_eval_eq
      refine (Icc_infinite (show (-1:ℝ)<1 by norm_num)).mono ?_
      intro t ht
      have B := bounds t ht
      simpa using le_antisymm B.2 (H ▸ B.1)
    rw [hconst,natDegree_C] at hnc
    exact Nat.lt_irrefl _ hnc
  exact (hlim 1 h1).eventually_lt (hlim 0 h0) hs

#print axioms eventually_strict_comparison_of_cluster

end KiwiLean.S0004
```

## `S0004StrictAverage.lean`

Source SHA-256 `00447f8d6ed4bce19eafafe87621925dd43125fed62db2c2afa5fdb8b39f5f87`, object `1b2397a9f818e399ede0d1408baa8f18e41f7539422bd697fe886a7c4c5e18c9`, log `faf5e89934951700fe839138e88393c5f310ada15e4076d2809665482cbf115b`. Strict exit 0.

Checked: `KiwiLean.S0004.strict_raw_cluster_average`; standard axioms only.

```lean
import KiwiLean.S0004.SelectedCluster
import KiwiLean.S0004.ClusterPolynomial
import S0004QuasiconcaveLimit
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Assemble the strict cluster comparison for actual finite sums of chain
volumes. The shift may depend continuously on the common compact rectangle of
endpoint samples. No polynomial, coefficient integrability, scaling limit, or
positive gap is postulated by the caller. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory Polynomial
open scoped Polynomial BigOperators Topology
noncomputable section

private lemma continuous_coeff_product {f g : ℝ → ℝ[X]}
    (hf : ∀j, Continuous (fun x => (f x).coeff j)) (hg : ∀j, Continuous (fun x => (g x).coeff j)) (j:ℕ) :
    Continuous (fun x => (f x*g x).coeff j) := by
  simp_rw [coeff_mul]
  exact continuous_finsetSum _ (fun i _ => (hf i.1).mul (hg i.2))

lemma continuous_shifted_coeff (P : ℝ[X]) (δ : ℝ) (j : ℕ) :
    Continuous (fun x : ℝ => (P.comp (C x + C δ * X)).coeff j) := by
  let F (t : ℝ) : ℝ[X] := C t + C δ * X
  have hF (i : ℕ) : Continuous (fun x => (F x).coeff i) := by
    simp only [F,coeff_add,coeff_C]
    by_cases h : i=0 <;> simp [h] <;> fun_prop
  have hpow (n : ℕ) (i : ℕ) : Continuous (fun x => ((F x)^n).coeff i) := by
    induction n generalizing i with
    | zero => simp; exact continuous_const
    | succ n ih => simp only [pow_succ]; exact continuous_coeff_product ih hF i
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [add_comp,coeff_add]
    change Continuous ((fun x => (P.comp (C x+C δ*X)).coeff j) + fun x => (Q.comp (C x+C δ*X)).coeff j)
    exact hp.add hq
  | monomial n c => simp only [monomial_comp,coeff_C_mul]; exact continuous_const.mul (hpow n j)

/-- The nontrivial assignments on the actual finite sample set. -/
def properAssignments (k : ℕ) : Finset (Finset (Fin (k+2))) :=
  Finset.univ.filter (fun S => S.Nonempty ∧ Sᶜ.Nonempty)

lemma properAssignments_nonempty (k : ℕ) : (properAssignments k).Nonempty := by
  let i : Fin (k+2) := ⟨0,by omega⟩
  let j : Fin (k+2) := ⟨1,by omega⟩
  have ne : j≠i := by intro h; have H:=congrArg Fin.val h; change (1:ℕ)=0 at H; omega
  refine ⟨{i},Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.singleton_nonempty _,⟨j,?_⟩⟩⟩
  simpa using ne

/-- The true normalized polynomial of the surviving assignments. -/
def actualClusterPoly (k : ℕ) (a s b W : ℝ) : ℝ[X] :=
  clusterPolynomial (properAssignments k) (k+2) W
    (fun S => selectedWeight S a s b * selectedWeight Sᶜ a s b) Finset.card

lemma actualClusterPoly_nonconstant (k : ℕ) {a s b W : ℝ} (has : a<s) (hsb : s<b) (hW : 0<W) :
    0 < (actualClusterPoly k a s b W).natDegree := by
  apply clusterPolynomial_nonconstant _ (properAssignments_nonempty k) _ W hW
  · intro j _; exact mul_pos (selectedWeight_pos _ has hsb) (selectedWeight_pos _ has hsb)
  · intro j hj
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hj
    have H := j.card_add_card_compl
    simp only [Fintype.card_fin] at H
    exact ⟨Finset.card_pos.mpr h1,by have := Finset.card_pos.mpr h2; omega⟩

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

def rawClusterAverage (μ : Measure Ω) (k:ℕ) (a s b B : ℝ) (U V : ClusterCeiling (k+2) Ω B) (e:ℝ) : ℝ :=
  ∑ S : Finset (Fin (k+2)), ∫ ω, selectedMass (uniformCluster k a s b e) (U.sample e ω) S *
    selectedMass (uniformCluster k a s b e) (V.sample e ω) Sᶜ ∂μ

lemma averagedCluster_eq_raw_div (μ : Measure Ω) (k:ℕ) (a s b B : ℝ) (U V : ClusterCeiling (k+2) Ω B) (e:ℝ) :
    averagedCluster μ k a s b B U V e = rawClusterAverage μ k a s b B U V e / e^k := by
  simp only [averagedCluster,rawClusterAverage,integral_div,Finset.sum_div]

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω]

/-- Eventual *unscaled* strict gain at distinct physical clustered positions,
obtained from the all-assignment DCT and nonconstant shifted polynomial.
The remaining geometric inputs here, evenness and quasiconcavity at actual
positions, belong to the separate conditional Steiner/mixed-volume argument. -/
theorem strict_raw_cluster_average (μ : Measure Ω) [IsFiniteMeasure μ]
    {a s b W B δ : ℝ} (has : a<s) (hsb : s<b) (hB : 0≤B) (hW : 0<W) (hδ : δ≠0)
    (hμ : μ.real univ ≠ 0) (r : Ω → ℝ) (hr : Continuous r)
    (U V : ℝ → ClusterCeiling (k+2) Ω B)
    (hu : ∀ t∈Icc (-1:ℝ) 1, ∀ ω, (U t).limit ω = r ω + δ*t)
    (hv : ∀ t∈Icc (-1:ℝ) 1, ∀ ω, (V t).limit ω = W-(r ω + δ*t))
    (hqc : ∀ᶠ e in 𝓝[>] (0:ℝ), QuasiconcaveOn ℝ (Icc (-1:ℝ) 1)
      (fun t => rawClusterAverage μ k a s b B (U t) (V t) e))
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t∈Icc (-1:ℝ) 1,
      rawClusterAverage μ k a s b B (U (-t)) (V (-t)) e = rawClusterAverage μ k a s b B (U t) (V t) e) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), rawClusterAverage μ k a s b B (U 1) (V 1) e <
      rawClusterAverage μ k a s b B (U 0) (V 0) e := by
  let P := actualClusterPoly k a s b W
  let Q := shiftedAverage μ P r δ
  let J (e t : ℝ) := averagedCluster μ k a s b B (U t) (V t) e
  have hj (e t : ℝ) : J e t = rawClusterAverage μ k a s b B (U t) (V t) e / e^k :=
    averagedCluster_eq_raw_div ..
  have hnc : 0<Q.natDegree := shiftedAverage_nonconstant μ P r δ hδ hμ (actualClusterPoly_nonconstant k has hsb hW)
  have hqcJ : ∀ᶠ e in 𝓝[>] (0:ℝ), QuasiconcaveOn ℝ (Icc (-1:ℝ) 1) (J e) := by
    filter_upwards [hqc,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e hq he0
    simp_rw [show J e = (fun z : ℝ => z/e^k) ∘ (fun t => rawClusterAverage μ k a s b B (U t) (V t) e) by funext t; exact hj e t]
    exact QuasiconcaveOn.monotone_comp (fun _ _ h => div_le_div_of_nonneg_right h (pow_pos he0 k).le) hq
  have heJ : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t∈Icc (-1:ℝ) 1, J e (-t)=J e t :=
    he.mono (fun e H t ht => by rw [hj,hj,H t ht])
  have hi (j : ℕ) : Integrable (fun ω => (P.comp (C (r ω)+C δ*X)).coeff j) μ :=
    ((continuous_shifted_coeff P δ j).comp hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lim (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) : Tendsto (fun e => J e t) (𝓝[>] (0:ℝ)) (𝓝 (Q.eval t)) := by
    have H := tendsto_averagedCluster μ has hsb hB (U t) (V t)
    have heq : (∑ S ∈ properAssignments k, ∫ ω, selectedWeight S a s b * (U t).limit ω^S.card *
      (selectedWeight Sᶜ a s b * (V t).limit ω^Sᶜ.card) ∂μ) = Q.eval t := by
      rw [eval_shiftedAverage μ P r δ hδ (fun j _ => hi j) t]
      simp only [P,actualClusterPoly,clusterPolynomial_eval]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro S _
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro ω
        dsimp only
        rw [hu t ht ω,hv t ht ω,Finset.card_compl,Fintype.card_fin]
        ring
      · intro S _
        apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        fun_prop
    exact heq ▸ H
  have H := eventually_strict_comparison_of_cluster J Q hnc hqcJ heJ lim
  filter_upwards [H,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e hh he0
  rw [hj,hj] at hh
  exact (div_lt_div_iff_of_pos_right (pow_pos he0 k)).mp hh

#print axioms strict_raw_cluster_average
end
end KiwiLean.S0004
```

## `S0004EndpointMarginal.lean`

Source SHA-256 `92498457fa385160ed8bea75fc17b137896457b9db886160edc99fda0f8cc162`, object `48aaa287d5afe987a4ffb3ce354eb32f76d1fa6d9f5064b9c172be8f7359b9b4`, log `f0520181241369c99a0e81bbf422f48142f55cd58a3c3134e6a2c250357317e9`. Strict exit 0.

Checked: `KiwiLean.S0004.quasiconcave_endpoint_integral`; standard axioms only.

```lean
import S0004FibreData
import KiwiLean.ThirdParty.HoBrunnMinkowski.PrekopaLeindler
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Quasiconvex

/-! Convert the already-vendored Ho sum-form Prékopa–Leindler into the usual
normalized barycentric version for the *two actual extreme-height coordinates*.
No alternate upstream library is needed. The dilation Jacobians exactly cancel
the published Ho prefactor. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology
noncomputable section

lemma lintegral_endpoint_dilate (f : EndpointPlane → ℝ≥0∞) (hf : Measurable f) {c:ℝ} (hc : 0<c) :
    (∫⁻ x : EndpointPlane, f (c⁻¹ • x)) = ENNReal.ofReal (c^2) * ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_const_smul _),Measure.map_addHaar_smul volume (inv_ne_zero hc.ne'),
    lintegral_smul_measure,smul_eq_mul,Module.finrank_fin_fun,inv_pow,inv_inv,abs_of_nonneg (sq_nonneg c)]

/-- The factor on the left of the Ho theorem is canceled by the two true
area Jacobians; the functions may vanish or take the value infinity. -/
theorem endpoint_prekopa {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (f g h : EndpointPlane → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (H : ∀ x y, f x^a * g y^b ≤ h (a • x+b • y)) :
    (∫⁻ x, f x)^a * (∫⁻ x, g x)^b ≤ ∫⁻ x, h x := by
  have h1 : b<1 := by linarith
  have ha' : 1-b=a := by linarith
  let F (x : EndpointPlane) := f (a⁻¹ • x)
  let G (x : EndpointPlane) := g (b⁻¹ • x)
  have hp : KiwiLean.ThirdParty.HoBrunnMinkowski.PLConditions 2 b F G h := by
    refine ⟨hb,h1,hf.comp (measurable_const_smul _),hg.comp (measurable_const_smul _),hh,fun x y => ?_⟩
    simpa [F,G,ha',smul_inv_smul₀ ha.ne',smul_inv_smul₀ hb.ne'] using H (a⁻¹ • x) (b⁻¹ • y)
  have hp' := KiwiLean.ThirdParty.HoBrunnMinkowski.prekopa_leindler (d:=1) hp
  simp only [Nat.cast_one] at hp'
  change ENNReal.ofReal (((1-b)^((1+1)*(1-b)) * b^((1+1)*b))⁻¹) * (∫⁻ x, f (a⁻¹ • x))^(1-b) *
    (∫⁻ x, g (b⁻¹ • x))^b ≤ ∫⁻ x, h x at hp'
  rw [ha',show (1+1:ℝ)=2 by norm_num,lintegral_endpoint_dilate f hf ha,lintegral_endpoint_dilate g hg hb,
    ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    ENNReal.ofReal_rpow_of_pos (pow_pos ha 2),ENNReal.ofReal_rpow_of_pos (pow_pos hb 2)] at hp'
  have ap : (a^2)^a = a^(2*a) := (Real.rpow_natCast_mul ha.le 2 a).symm
  have bp : (b^2)^b = b^(2*b) := (Real.rpow_natCast_mul hb.le 2 b).symm
  rw [ap,bp] at hp'
  let A := a^(2*a)
  let B := b^(2*b)
  have hpA : 0<A := Real.rpow_pos_of_pos ha _
  have hpB : 0<B := Real.rpow_pos_of_pos hb _
  have cancel : ENNReal.ofReal ((A*B)⁻¹) * ENNReal.ofReal A * ENNReal.ofReal B = 1 := by
    rw [mul_assoc,← ENNReal.ofReal_mul hpA.le,← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hpA hpB).le),
      inv_mul_cancel₀ (mul_pos hpA hpB).ne',ENNReal.ofReal_one]
  refine le_trans (le_of_eq ?_) hp'
  calc
    _ = (ENNReal.ofReal ((A*B)⁻¹)*ENNReal.ofReal A*ENNReal.ofReal B) * ((∫⁻ x, f x)^a*(∫⁻ x, g x)^b) := by rw [cancel,one_mul]
    _ = _ := by dsimp only [A,B]; ac_rfl

/-- Real-valued normalized version, using measurability and finiteness of the
actual compactly supported rectangle profiles. -/
theorem endpoint_prekopa_real {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (f g h : EndpointPlane → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (fi : Integrable f) (gi : Integrable g) (hi : Integrable h)
    (fn : ∀x,0≤f x) (gn : ∀x,0≤g x) (hn : ∀x,0≤h x)
    (H : ∀ x y, f x^a * g y^b ≤ h (a • x+b • y)) :
    (∫ x, f x)^a * (∫ x, g x)^b ≤ ∫ x, h x := by
  have HP := endpoint_prekopa ha hb hab (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (g x))
    (fun x => ENNReal.ofReal (h x)) hf.ennreal_ofReal hg.ennreal_ofReal hh.ennreal_ofReal (by
      intro x y
      rw [ENNReal.ofReal_rpow_of_nonneg (fn x) ha.le,ENNReal.ofReal_rpow_of_nonneg (gn y) hb.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (fn x) a)]
      exact ENNReal.ofReal_le_ofReal (H x y))
  rw [←ofReal_integral_eq_lintegral_ofReal fi (.of_forall fn),←ofReal_integral_eq_lintegral_ofReal gi (.of_forall gn),
    ←ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fn) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg gn) hb.le,←ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fn) _)] at HP
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp HP

/-- Convex superlevels of the normalized, physical two-coordinate integral. -/
theorem quasiconcave_endpoint_integral (D : Set ℝ) (hD : Convex ℝ D) (f : ℝ → EndpointPlane → ℝ)
    (hm : ∀t∈D,Measurable (f t)) (hi : ∀t∈D,Integrable (f t)) (hn : ∀t∈D,∀x,0≤f t x)
    (hc : ∀t∈D, ∀u∈D, ∀a b:ℝ, 0<a → 0<b → a+b=1 → ∀x y,
      f t x ^ a * f u y ^ b ≤ f (a*t+b*u) (a • x+b • y)) :
    QuasiconcaveOn ℝ D (fun t => ∫ x, f t x) := by
  intro r t ht u hu a b ha hb hab
  have htu : a*t+b*u ∈ D := hD ht.1 hu.1 ha hb hab
  refine ⟨htu,?_⟩
  change r ≤ ∫ x, f (a*t+b*u) x
  rcases ha.eq_or_lt with he | ha
  · have hb1 : b=1 := by linarith
    simpa [←he,hb1] using hu.2
  rcases hb.eq_or_lt with he | hb
  · have ha1 : a=1 := by linarith
    simpa [←he,ha1] using ht.2
  by_cases hr : 0<r
  · have hp := endpoint_prekopa_real ha hb hab (f t) (f u) (f (a*t+b*u)) (hm t ht.1) (hm u hu.1) (hm _ htu)
      (hi t ht.1) (hi u hu.1) (hi _ htu) (hn t ht.1) (hn u hu.1) (hn _ htu) (hc t ht.1 u hu.1 a b ha hb hab)
    have hp' := mul_le_mul (Real.rpow_le_rpow hr.le ht.2 ha.le) (Real.rpow_le_rpow hr.le hu.2 hb.le)
      (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (integral_nonneg (hn t ht.1)) _)
    rw [←Real.rpow_add hr,hab,Real.rpow_one] at hp'
    exact hp'.trans hp
  · exact (le_of_not_gt hr).trans (integral_nonneg (hn _ htu))

#print axioms quasiconcave_endpoint_integral
end
end KiwiLean.S0004
```

