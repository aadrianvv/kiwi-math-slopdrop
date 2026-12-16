import KiwiLean.R401.GorensteinProjectionProved

/-!
# R401: fixed-codimension least vector and socle degrees four and five

For i=1 the simultaneous lower algebra minimizes the entire Hilbert
vector at fixed h₁=n, not just each entry using a different algebra.
Perfect trace symmetry supplies the upper half; degree zero and d
are one-dimensional and every higher degree vanishes. For d=2 or 3
symmetry already forces the vector and fresh pure powers realize it.

For d=4 or 5 the only independent entry beyond h₁ is h₂, so the
exact whole-vector families are (1,n,s,n,1) and (1,n,s,s,n,1) for
the exact integer interval of equation (1) with i=1 and j=2.
-/

namespace KiwiLean.R401.FixedCodimension

open Module MvPolynomial
open ColexShadow Monomial LowerInterval
open ApolarAlgebra ApolarTrace TaggedApolarForm TaggedApolarRank TaggedTraceShape
open PencilNecessity GorensteinProjection GorensteinUpperEndpoint ProjectionSimultaneous

noncomputable section

universe u
variable {K : Type u} [Field K]

section SourceIdentities

variable {A : Type*} [CommRing A] [Algebra K A] [FiniteDimensional K A]

/-- Degree-one generation and nonzero socle force h₀=1. -/
theorem source_finrank_zero {d : ℕ} (S : GradedSource K A d) :
    finrank K (S.piece 0) = 1 := by
  have dPos : 0 < finrank K (S.piece d) := by rw [S.top_dimension]; decide
  let _ : Nontrivial (S.piece d) := Module.finrank_pos_iff.mp dPos
  let _ : Nontrivial A := (Subtype.val_injective (p := fun x : A => x ∈ S.piece d)).nontrivial
  rw [← S.generated 0,pow_zero,Submodule.one_eq_span,finrank_span_singleton one_ne_zero]

omit [FiniteDimensional K A] in
/-- Exhaustion propagates to all higher pieces by the actual graded
degree-one generation. -/
theorem source_piece_above_eq_bot {d r : ℕ} (S : GradedSource K A d)
    (aboveTop : S.piece (d+1)=⊥) (above : d < r) : S.piece r = ⊥ := by
  have split : d+1+(r-(d+1))=r := Nat.add_sub_of_le above
  rw [← S.generated r,← split,pow_add,S.generated (d+1),aboveTop,Submodule.bot_mul]

theorem source_finrank_min {d r : ℕ} (S : GradedSource K A d) (inside : r≤d) :
    finrank K (S.piece r) = finrank K (S.piece (min r (d-r))) := by
  by_cases small : r≤d-r
  · rw [min_eq_left small]
  · rw [min_eq_right (le_of_not_ge small),source_piece_symmetry S inside]

/-- In positive socle degree the codimension cannot be zero. -/
theorem source_codimension_positive {d : ℕ} (S : GradedSource K A d) (positive : 0 < d) :
    0 < finrank K (S.piece 1) := by
  by_contra! notPositive
  have zero : finrank K (S.piece 1)=0 := by omega
  have bot : S.piece 1=⊥ := Submodule.finrank_eq_zero.mp zero
  have h := S.top_dimension
  rw [← S.generated d,bot,Submodule.bot_pow (ne_of_gt positive),finrank_bot] at h
  exact Nat.zero_ne_one h

private theorem min_bound_half {d r : ℕ} (inside : r≤d) : 2*min r (d-r)≤d := by
  by_cases small : r≤d-r
  · rw [min_eq_left small]; omega
  · rw [min_eq_right (le_of_not_ge small)]; omega

end SourceIdentities

/-- Read the actual full Hilbert vector of a data-bearing profile. -/
def fullVector {d i n : ℕ} {value : ℕ → ℕ} (W : ProfileWitness K d i n value) (r : ℕ) : ℕ := by
  letI := W.ring
  letI := W.algebra
  exact finrank K (W.source.piece r)

/-- The actual possible whole Hilbert vectors at fixed h₁=n,
zero-extended beyond d. -/
def HilbertVectors (K : Type u) [Field K] (d n : ℕ) : Set (ℕ → ℕ) :=
  {h | ∃ value : ℕ → ℕ, ∃ W : ProfileWitness K d 1 n value, fullVector W = h}

/-- The sequence obtained by symmetrically continuing all the
checked simultaneous lower endpoints at i=1. -/
def leastVector (d n r : ℕ) : ℕ :=
  if r≤d then
    let k := min r (d-r)
    if k=0 then 1 else if k=1 then n else colexLower d 1 k n
  else 0

/-- For d=2 or 3 the pure powers give the sole admissible shape.
For larger socle degree use the simultaneous lower construction. -/
theorem has_codimension_lower_profile {d n : ℕ}
    (char : GoodCharacteristic K d) (socle : 2≤d) (nPos : 0 < n) :
    Nonempty (ProfileWitness K d 1 n (fun j => colexLower d 1 j n)) := by
  by_cases nontrivialRange : 4≤d
  · exact simultaneous_exact_lower char.scalar_nonzero (by decide) nontrivialRange nPos
  · let P := initialPrefix 0 (d-1) 0
    let W := Fin n
    let F : MvPolynomial (Vars (Fin 1) P W) K := form d (paddedTerms P 0)
    let top := ordinaryTop d F
    have rankI : finrank K (grade top 1) = n := by
      rw [grade_finrank]
      have h := colex_form_middle_degree (K:=K) (ω:=W) 0 d 1 0 1 (by decide) le_rfl
        (by omega) char.scalar_nonzero
      change finrank K (InverseSystemQuotient.quotientPiece (apolarIdeal top) 1) =
        shadowSize 0 (d-1) 1 0 + shadowSize 0 (d-1) (d-1) 0 + Fintype.card W at h
      simpa only [zero_shadowSize,zero_add, Fintype.card_fin,W] using h
    have nonzero := top_ne_zero_of_positive_grade top 1 (rankI.symm ▸ nPos)
    let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
    refine ⟨{ carrier := AlgebraOf top
              source := gradedSource top nonzero
              artinian := algebra_artinian top
              grading := ⟨standardGrading top⟩
              aboveTop := grade_above top (Nat.lt_succ_self d)
              first := rankI
              firstHalf := ?_ }⟩
    intro j before half
    omega

/-- The witness realizes the whole symmetric least vector. -/
theorem realized_leastVector {d n : ℕ}
    (char : GoodCharacteristic K d) (socle : 2≤d) (nPos : 0 < n) :
    leastVector d n ∈ HilbertVectors K d n := by
  obtain ⟨W⟩ := has_codimension_lower_profile char socle nPos
  refine ⟨_,W,?_⟩
  let _ := W.ring
  let _ := W.algebra
  let _ := W.finite
  funext r
  change finrank K (W.source.piece r) = leastVector d n r
  by_cases inside : r≤d
  · have half := min_bound_half inside
    rw [source_finrank_min W.source inside,leastVector,ite_eq_left inside]
    generalize hk : min r (d-r) = k at *
    dsimp only
    split_ifs with hz ho
    · rw [hz,source_finrank_zero]
    · rw [ho,W.first]
    · exact W.firstHalf k (by omega) half
  · rw [leastVector,ite_eq_right inside,source_piece_above_eq_bot W.source W.aboveTop (lt_of_not_ge inside),
      finrank_bot]

/-- Every original-field source dominates the fixed-codimension
least vector, including finite fields in the stated range. -/
theorem source_ge_leastVector {A : Type*} [CommRing A] [Algebra K A] [FiniteDimensional K A]
    {d n : ℕ} (char : GoodCharacteristic K d) (S : GradedSource K A d)
    (above : S.piece (d+1)=⊥) (entry : finrank K (S.piece 1)=n) :
    ∀ r, leastVector d n r ≤ finrank K (S.piece r) := by
  intro r
  by_cases inside : r≤d
  · have half := min_bound_half inside
    rw [source_finrank_min S inside,leastVector,ite_eq_left inside]
    generalize hk : min r (d-r) = k at *
    dsimp only
    split_ifs with hz ho
    · rw [hz,source_finrank_zero]
    · rw [ho,entry]
    · have lower := (source_entry_in_exact_interval
        (KiwiLean.R401.MacaulaySupplier.ordinary_macaulay_hilbert_growth (AlgebraicClosure K))
        S above (i:=1) (j:=k) (iPos:=by decide) (before:=by omega) half char).1
      simpa only [entry] using lower
  · rw [leastVector,ite_eq_right inside]
    exact Nat.zero_le _

/-- Pointwise least Hilbert function in the whole fixed-codimension
class, not merely minimality of individual entries. -/
theorem leastVector_isLeast {d n : ℕ}
    (char : GoodCharacteristic K d) (socle : 2≤d) (nPos : 0 < n) :
    IsLeast (HilbertVectors K d n) (leastVector d n) := by
  refine ⟨realized_leastVector char socle nPos,?_⟩
  rintro h ⟨value,W,rfl⟩ r
  let _ := W.ring
  let _ := W.algebra
  let _ := W.finite
  exact source_ge_leastVector char W.source W.aboveTop W.first r

/-- Symmetry leaves only h₂ to specify in degrees four and five. -/
def shortVector (d n s r : ℕ) : ℕ :=
  if r≤d then
    let k := min r (d-r)
    if k=0 then 1 else if k=1 then n else s
  else 0

theorem shortVector_four_values (n s : ℕ) :
    [shortVector 4 n s 0,shortVector 4 n s 1,shortVector 4 n s 2,shortVector 4 n s 3,shortVector 4 n s 4] =
      [1,n,s,n,1] := by simp [shortVector]

theorem shortVector_five_values (n s : ℕ) :
    [shortVector 5 n s 0,shortVector 5 n s 1,shortVector 5 n s 2,shortVector 5 n s 3,
      shortVector 5 n s 4,shortVector 5 n s 5] = [1,n,s,s,n,1] := by simp [shortVector]

theorem source_short_vector_shape {A : Type*} [CommRing A] [Algebra K A] [FiniteDimensional K A]
    {d n s : ℕ} (short : d=4 ∨ d=5) (S : GradedSource K A d)
    (above : S.piece (d+1)=⊥)
    (first : finrank K (S.piece 1)=n) (second : finrank K (S.piece 2)=s) :
    (fun r => finrank K (S.piece r)) = shortVector d n s := by
  funext r
  by_cases inside : r≤d
  · have half := min_bound_half inside
    rw [source_finrank_min S inside,shortVector,ite_eq_left inside]
    generalize hk : min r (d-r) = k at *
    dsimp only
    split_ifs with hz ho
    · rw [hz,source_finrank_zero]
    · rw [ho,first]
    · have eq : k=2 := by omega
      rwa [eq]
  · rw [shortVector,ite_eq_right inside,
      source_piece_above_eq_bot S above (lt_of_not_ge inside),finrank_bot]

/-- The exact entire Hilbert vector ranges in socle degrees four and
five, up to the explicit zero extension after the socle. -/
theorem shortVector_classification {d n : ℕ} (short : d=4 ∨ d=5)
    (char : GoodCharacteristic K d) (nPos : 0 < n) (h : ℕ → ℕ) :
    h ∈ HilbertVectors K d n ↔
      ∃ s, colexLower d 1 2 n ≤ s ∧ s ≤ colexUpper 1 2 n ∧ h = shortVector d n s := by
  have half : 2*2≤d := by omega
  constructor
  · rintro ⟨value,W,rfl⟩
    let _ := W.ring
    let _ := W.algebra
    let _ := W.finite
    let s := finrank K (W.source.piece 2)
    have within := source_entry_in_exact_interval
      (KiwiLean.R401.MacaulaySupplier.ordinary_macaulay_hilbert_growth (AlgebraicClosure K))
      W.source W.aboveTop (i:=1) (j:=2) (iPos:=by decide) (before:=by decide) half char
    have bounds : colexLower d 1 2 n ≤ s ∧ s ≤ colexUpper 1 2 n := by
      simpa only [s,W.first] using within
    exact ⟨s,bounds.1,bounds.2,source_short_vector_shape short W.source W.aboveTop W.first rfl⟩
  · rintro ⟨s,lower,upper,rfl⟩
    obtain ⟨W⟩ := (GorensteinProjectionProved.exact_two_entry_projection char
      (iPos:=by decide) (before:=by decide) half nPos).mpr ⟨lower,upper⟩
    let _ := W.ring
    let _ := W.algebra
    let _ := W.dimensionFinite
    let Z : ProfileWitness K d 1 n (shortVector d n s) :=
      { carrier := W.carrier
        source := W.source
        artinian := W.artinian
        grading := W.grading
        aboveTop := W.aboveTop
        first := W.first
        firstHalf := by
          intro j before hj
          have eq : j=2 := by omega
          subst j
          have shape := source_short_vector_shape short W.source W.aboveTop W.first W.second
          exact congrFun shape 2 }
    exact ⟨shortVector d n s,Z,source_short_vector_shape short W.source W.aboveTop W.first W.second⟩

/-- The explicit quadratic upper endpoint in both short socle
degrees, i.e. degree one Macaulay raising. -/
theorem colexUpper_one_two (n : ℕ) : colexUpper 1 2 n = (n+1).choose 2 := by
  change macaulayRaise 1 n = (n+1).choose 2
  simpa only [Nat.add_zero,Nat.zero_add,Nat.choose_one_right] using macaulayRaise_choose n 0

/-- The classification as an exact iff even without supplying codimension
positivity. Both short shapes and their shared upper bound are explicit. -/
theorem shortVector_classification_all_codimensions {d n : ℕ} (short : d=4 ∨ d=5)
    (char : GoodCharacteristic K d) (h : ℕ → ℕ) :
    h ∈ HilbertVectors K d n ↔ 0 < n ∧
      ∃ s, colexLower d 1 2 n ≤ s ∧ s ≤ (n+1).choose 2 ∧ h=shortVector d n s := by
  constructor
  · intro valid
    have pos : 0 < n := by
      obtain ⟨value,W,_⟩ := valid
      let _ := W.ring
      let _ := W.algebra
      let _ := W.finite
      have h₁ := source_codimension_positive W.source (by omega)
      rwa [W.first] at h₁
    exact ⟨pos,by
      rw [← colexUpper_one_two]
      exact (shortVector_classification short char pos h).mp valid⟩
  · rintro ⟨pos,classified⟩
    apply (shortVector_classification short char pos h).mpr
    rwa [colexUpper_one_two]

end

end KiwiLean.R401.FixedCodimension
