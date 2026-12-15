module

public import KiwiLean.R401.TaggedApolarRank
public import KiwiLean.R401.ApolarMonomialMatrix

@[expose] public section

/-!
# R401 §5: supports of the tagged form in the full apolar matrix

This encodes ordinary exponents of (11) before any mixed operator
rows or columns are discarded.
-/

namespace KiwiLean.R401.TaggedTraceShape

open scoped BigOperators
open Module ColexRealizationShadow TaggedApolarRank ApolarMonomialMatrix

noncomputable section

variable {K σ τ ω : Type*} [Field K] [Fintype σ] [Fintype τ] [Fintype ω]

abbrev Vars (σ τ ω : Type*) := σ ⊕ (τ ⊕ ω)

def oldPart (a : Vars σ τ ω → ℕ) (x : σ) := a (.inl x)
def tagPart (a : Vars σ τ ω → ℕ) (z : τ) := a (.inr (.inl z))
def purePart (a : Vars σ τ ω → ℕ) (w : ω) := a (.inr (.inr w))

def combine (u : σ → ℕ) (v : τ → ℕ) (w : ω → ℕ) : Vars σ τ ω → ℕ :=
  Sum.elim u (Sum.elim v w)

omit [Fintype σ] [Fintype τ] [Fintype ω] in
theorem combine_parts (a : Vars σ τ ω → ℕ) : combine (oldPart a) (tagPart a) (purePart a) = a := by
  funext x
  rcases x with x | z | w <;> rfl

theorem sum_combine (a : σ → ℕ) (b : τ → ℕ) (c : ω → ℕ) :
    (∑ x, combine a b c x) = (∑ x, a x)+(∑ x, b x)+(∑ x, c x) := by
  rw [Fintype.sum_sum_type]
  simp only [combine, Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, add_assoc]

def indicator {α : Type*} (a : α) (n : ℕ) (b : α) : ℕ := by
  classical
  exact if b=a then n else 0

@[simp] theorem indicator_same {α : Type*} (a : α) (n : ℕ) : indicator a n a = n := by
  classical
  simp [indicator]

@[simp] theorem indicator_ne {α : Type*} {a b : α} (n : ℕ) (ne : b ≠ a) :
    indicator a n b = 0 := by
  classical
  simp [indicator, ne]

@[simp] theorem sum_indicator {α : Type*} [Fintype α] (a : α) (n : ℕ) :
    ∑ b, indicator a n b = n := by
  classical
  simp [indicator]

abbrev Active (σ τ ω : Type*) [Fintype σ] (r : ℕ) :=
  Exponent σ r ⊕ ((τ × Exponent σ (r-1)) ⊕ ω)

/-- Active old, one-tag, and pure monomials in any nonzero degree. -/
def activeRep {r : ℕ} (positive : 0 < r) : Active σ τ ω r → Exponent (Vars σ τ ω) r
  | .inl a => ⟨combine a.val 0 0, by rw [sum_combine, a.property]; simp⟩
  | .inr (.inl (z,a)) => ⟨combine a.val (indicator z 1) 0, by
      rw [sum_combine, a.property, sum_indicator]
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
      omega⟩
  | .inr (.inr w) => ⟨combine 0 0 (indicator w r), by rw [sum_combine, sum_indicator]; simp⟩

/-- Exact top support exponent z*T_z. -/
def tagTarget (terms : τ → σ → ℕ) (z : τ) : Vars σ τ ω → ℕ :=
  combine (terms z) (indicator z 1) 0

/-- Exact top support exponent w^d. -/
def pureTarget (d : ℕ) (w : ω) : Vars σ τ ω → ℕ :=
  combine 0 0 (indicator w d)

/-- The trace has exactly the tag and pure-power support of (11),
with weights left explicit (ordinary apolarity supplies factorials). -/
def traceValues {d : ℕ} (terms : τ → σ → ℕ) (coeff : τ → K) (pureCoeff : ω → K)
    (a : Exponent (Vars σ τ ω) d) : K := by
  classical
  exact (∑ z, if a.val=tagTarget terms z then coeff z else 0) +
    ∑ w, if a.val=pureTarget d w then pureCoeff w else 0

theorem support_of_trace_nonzero {d : ℕ} (terms : τ → σ → ℕ) (coeff : τ → K)
    (pureCoeff : ω → K) (a : Exponent (Vars σ τ ω) d)
    (nonzero : traceValues terms coeff pureCoeff a ≠ 0) :
    (∃ z, a.val=tagTarget terms z) ∨ ∃ w, a.val=pureTarget d w := by
  classical
  by_contra! none
  exact nonzero (by simp [traceValues, none.1, none.2])

omit [Fintype σ] [Fintype τ] [Fintype ω] in
theorem tagTarget_components (terms : τ → σ → ℕ) (z : τ) :
    oldPart (tagTarget (ω:=ω) terms z) = terms z ∧
    tagPart (tagTarget (ω:=ω) terms z) = indicator z 1 ∧
    purePart (tagTarget (ω:=ω) terms z) = 0 := ⟨rfl,rfl,rfl⟩

/-- A monomial whose tag and pure exponents are all zero is old. -/
theorem active_of_old {r : ℕ} (hr : 0 < r) (a : Exponent (Vars σ τ ω) r)
    (tagZero : tagPart a.val = 0) (pureZero : purePart a.val = 0) :
    a ∈ Set.range (activeRep hr) := by
  have split := sum_combine (oldPart a.val) (tagPart a.val) (purePart a.val)
  rw [combine_parts, a.property, tagZero, pureZero] at split
  have rd : ∑ x, oldPart a.val x = r := by simpa using split.symm
  refine ⟨.inl ⟨_,rd⟩, Subtype.ext ?_⟩
  change combine (oldPart a.val) 0 0 = a.val
  rw [← tagZero, ← pureZero, combine_parts]

/-- A monomial with exactly one tag and no pure-power variables is tagged. -/
theorem active_of_tag {r : ℕ} (hr : 0 < r) (a : Exponent (Vars σ τ ω) r) (z : τ)
    (oneTag : tagPart a.val = indicator z 1) (pureZero : purePart a.val = 0) :
    a ∈ Set.range (activeRep hr) := by
  have split := sum_combine (oldPart a.val) (tagPart a.val) (purePart a.val)
  rw [combine_parts, a.property, oneTag, pureZero, sum_indicator] at split
  simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at split
  have rd : ∑ x, oldPart a.val x = r-1 := by omega
  refine ⟨.inr (.inl (z,⟨_,rd⟩)), Subtype.ext ?_⟩
  change combine (oldPart a.val) (indicator z 1) 0 = a.val
  rw [← oneTag, ← pureZero, combine_parts]

/-- A monomial supported on just one pure variable is the corresponding power. -/
theorem active_of_pure {r : ℕ} (hr : 0 < r) (a : Exponent (Vars σ τ ω) r) (w : ω)
    (oldZero : oldPart a.val = 0) (tagZero : tagPart a.val = 0)
    (pureSide : ∀ u, u≠w → purePart a.val u = 0) :
    a ∈ Set.range (activeRep hr) := by
  have split := sum_combine (oldPart a.val) (tagPart a.val) (purePart a.val)
  rw [combine_parts, a.property, oldZero, tagZero] at split
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add] at split
  have value : purePart a.val w = r := by
    rw [Finset.sum_eq_single w] at split
    · exact split.symm
    · exact fun u _ diff => pureSide u diff
    · simp
  have pureEq : purePart a.val = indicator w r := by
    funext u
    by_cases uw : u=w
    · subst u; rw [indicator_same]; exact value
    · rw [indicator_ne _ uw, pureSide _ uw]
  refine ⟨.inr (.inr w), Subtype.ext ?_⟩
  change combine 0 0 (indicator w r) = a.val
  rw [← oldZero, ← tagZero, ← pureEq, combine_parts]


/-- In a nonzero tag pairing both monomials are active, with exactly one side tagged. -/
theorem summands_active_of_tag {r s : ℕ} (hr : 0<r) (hs : 0<s)
    (terms : τ → σ → ℕ) (z : τ)
    (a : Exponent (Vars σ τ ω) r) (b : Exponent (Vars σ τ ω) s)
    (hit : (fun x => a.val x + b.val x) = tagTarget terms z) :
    a ∈ Set.range (activeRep hr) ∧ b ∈ Set.range (activeRep hs) := by
  have pureZero (w : ω) : purePart a.val w = 0 ∧ purePart b.val w = 0 := by
    have e := congrFun hit (.inr (.inr w))
    change purePart a.val w + purePart b.val w = 0 at e
    omega
  have aPure : purePart a.val = 0 := funext (fun w => (pureZero w).1)
  have bPure : purePart b.val = 0 := funext (fun w => (pureZero w).2)
  have other (u : τ) (uz : u≠z) : tagPart a.val u = 0 ∧ tagPart b.val u = 0 := by
    have e := congrFun hit (.inr (.inl u))
    change tagPart a.val u + tagPart b.val u = indicator z 1 u at e
    rw [indicator_ne _ uz] at e
    omega
  have main : tagPart a.val z + tagPart b.val z = 1 := by
    have e := congrFun hit (.inr (.inl z))
    change tagPart a.val z + tagPart b.val z = indicator z 1 z at e
    rwa [indicator_same] at e
  by_cases az : tagPart a.val z = 0
  · have bz : tagPart b.val z = 1 := by omega
    have aTag : tagPart a.val = 0 := by
      funext u
      by_cases uz : u=z
      · subst u; exact az
      · exact (other u uz).1
    have bTag : tagPart b.val = indicator z 1 := by
      funext u
      by_cases uz : u=z
      · subst u; rw [indicator_same]; exact bz
      · rw [indicator_ne _ uz]; exact (other u uz).2
    exact ⟨active_of_old hr a aTag aPure, active_of_tag hs b z bTag bPure⟩
  · have aOne : tagPart a.val z = 1 := by omega
    have bZero : tagPart b.val z = 0 := by omega
    have aTag : tagPart a.val = indicator z 1 := by
      funext u
      by_cases uz : u=z
      · subst u; rw [indicator_same]; exact aOne
      · rw [indicator_ne _ uz]; exact (other u uz).1
    have bTag : tagPart b.val = 0 := by
      funext u
      by_cases uz : u=z
      · subst u; exact bZero
      · exact (other u uz).2
    exact ⟨active_of_tag hr a z aTag aPure, active_of_old hs b bTag bPure⟩

/-- A pure-power support term allows only powers in that same variable. -/
theorem summands_active_of_pure {d r s : ℕ} (hr : 0<r) (hs : 0<s)
    (w : ω) (a : Exponent (Vars σ τ ω) r) (b : Exponent (Vars σ τ ω) s)
    (hit : (fun x => a.val x + b.val x) = pureTarget d w) :
    a ∈ Set.range (activeRep hr) ∧ b ∈ Set.range (activeRep hs) := by
  have oldZero (x : σ) : oldPart a.val x = 0 ∧ oldPart b.val x = 0 := by
    have e := congrFun hit (.inl x)
    change oldPart a.val x + oldPart b.val x = 0 at e
    omega
  have tagZero (z : τ) : tagPart a.val z = 0 ∧ tagPart b.val z = 0 := by
    have e := congrFun hit (.inr (.inl z))
    change tagPart a.val z + tagPart b.val z = 0 at e
    omega
  have pureSide (u : ω) (uw : u≠w) : purePart a.val u = 0 ∧ purePart b.val u = 0 := by
    have e := congrFun hit (.inr (.inr u))
    change purePart a.val u + purePart b.val u = indicator w d u at e
    rw [indicator_ne _ uw] at e
    omega
  exact ⟨active_of_pure hr a w (funext (fun x => (oldZero x).1)) (funext (fun z => (tagZero z).1))
      (fun u hu => (pureSide u hu).1),
    active_of_pure hs b w (funext (fun x => (oldZero x).2)) (funext (fun z => (tagZero z).2))
      (fun u hu => (pureSide u hu).2)⟩

/-- Every nonzero entry of the actual full monomial coefficient matrix
has both row and column among the declared active monomials. -/
theorem fullMatrix_supported {d r : ℕ} (within : r ≤ d) (hr : 0<r) (hs : 0<d-r)
    (terms : τ → σ → ℕ) (coeff : τ → K) (pureCoeff : ω → K)
    (a : Exponent (Vars σ τ ω) r) (b : Exponent (Vars σ τ ω) (d-r))
    (nonzero : traceMatrix within (traceValues terms coeff pureCoeff) b a ≠ 0) :
    a ∈ Set.range (activeRep hr) ∧ b ∈ Set.range (activeRep hs) := by
  rcases support_of_trace_nonzero terms coeff pureCoeff (exponentSum within a b) nonzero with ⟨z,h⟩ | ⟨w,h⟩
  · exact summands_active_of_tag hr hs terms z a b h
  · exact summands_active_of_pure hr hs w a b h


section SupportedMatrix

variable {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

omit [Fintype m] in
/-- Rows and columns missing from a selected submatrix can be dropped
if every nonzero entry is on a selected row and column. -/
theorem rank_submatrix_of_support (A : Matrix m n K) (rows : m' → m) (cols : n' → n)
    (supported : ∀ i j, A i j ≠ 0 → i ∈ Set.range rows ∧ j ∈ Set.range cols) :
    (A.submatrix rows cols).rank = A.rank := by
  classical
  let C := Submodule.span K (Set.range A.col)
  let pickRows : (m → K) →ₗ[K] (m' → K) :=
    { toFun := fun f => f ∘ rows, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let kept : Submodule K (m → K) :=
    { carrier := {f | ∀ i ∉ Set.range rows, f i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro a b ha hb i hi
        change a i+b i=0
        rw [ha i hi, hb i hi, zero_add]
      smul_mem' := fun a f hf i hi => by change a * f i = 0; rw [hf i hi, mul_zero] }
  have allKept : C ≤ kept := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩ i hi
    by_contra hn
    exact hi (supported i j hn).1
  have pickedInjective : Function.Injective (pickRows.domRestrict C) := by
    intro f g equality
    apply Subtype.ext
    funext i
    by_cases hasRow : i ∈ Set.range rows
    · obtain ⟨j,rfl⟩ := hasRow
      exact congrFun equality j
    · exact ((allKept f.property) i hasRow).trans (((allKept g.property) i hasRow).symm)
  have dim := LinearMap.finrank_range_of_inj pickedInjective
  rw [LinearMap.range_domRestrict] at dim
  have imageSpan : C.map pickRows = Submodule.span K (Set.range (A.submatrix rows cols).col) := by
    rw [show C=Submodule.span K (Set.range A.col) from rfl, Submodule.map_span]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      by_cases hasCol : j ∈ Set.range cols
      · obtain ⟨k,rfl⟩ := hasCol
        exact Submodule.subset_span ⟨k,rfl⟩
      · have vanishes : pickRows (A.col j) = 0 := by
          funext i
          by_contra hn
          exact hasCol (supported (rows i) j hn).2
        rw [vanishes]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.subset_span ⟨A.col (cols k),⟨cols k,rfl⟩,rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  exact imageSpan ▸ dim

end SupportedMatrix

/-- Reorder the active rows to group the two cross blocks separately. -/
def activeRowRep {s : ℕ} (hs : 0<s) :
    ((τ × Exponent σ (s-1)) ⊕ (Exponent σ s ⊕ ω)) → Exponent (Vars σ τ ω) s :=
  fun x => activeRep hs (match x with
    | .inl a => .inr (.inl a)
    | .inr (.inl b) => .inl b
    | .inr (.inr w) => .inr (.inr w))

theorem activeRowRep_range {s : ℕ} (hs : 0<s) :
    Set.range (activeRowRep (σ:=σ) (τ:=τ) (ω:=ω) hs) = Set.range (activeRep hs) := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    rcases a with a | b | w
    · exact ⟨.inr (.inl a),rfl⟩
    · exact ⟨.inl b,rfl⟩
    · exact ⟨.inr (.inr w),rfl⟩
  · rintro _ ⟨a,rfl⟩
    rcases a with a | b | w
    · exact ⟨.inr (.inl a),rfl⟩
    · exact ⟨.inl b,rfl⟩
    · exact ⟨.inr (.inr w),rfl⟩

/-- Omit all mixed columns and rows by checked zero support. -/
theorem fullMatrix_rank_eq_active {d r : ℕ} (within : r ≤ d) (hr : 0<r) (hs : 0<d-r)
    (terms : τ → σ → ℕ) (coeff : τ → K) (pureCoeff : ω → K) :
    ((traceMatrix within (traceValues terms coeff pureCoeff)).submatrix
      (activeRowRep hs) (activeRep hr)).rank = (traceMatrix within (traceValues terms coeff pureCoeff)).rank := by
  apply rank_submatrix_of_support
  intro b a ha
  have h := fullMatrix_supported within hr hs terms coeff pureCoeff a b ha
  rw [activeRowRep_range]
  exact h.symm


omit [Fintype σ] [Fintype τ] [Fintype ω] in
theorem combine_add (a a' : σ → ℕ) (b b' : τ → ℕ) (c c' : ω → ℕ) :
    (fun x => combine a b c x + combine a' b' c' x) = combine (a+a') (b+b') (c+c') := by
  funext x
  rcases x with x | z | w <;> rfl

omit [Fintype σ] [Fintype τ] [Fintype ω] in
theorem combine_eq_iff {a a' : σ → ℕ} {b b' : τ → ℕ} {c c' : ω → ℕ} :
    combine a b c = combine a' b' c' ↔ a=a' ∧ b=b' ∧ c=c' := by
  constructor
  · intro e
    exact ⟨congrArg oldPart e, congrArg tagPart e, congrArg purePart e⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem indicator_injective {α : Type*} {n : ℕ} (nonzero : n ≠ 0) :
    Function.Injective (fun z : α => indicator z n) := by
  intro a b eq
  by_contra ne
  have atA : indicator a n a = indicator b n a := congrFun eq a
  rw [indicator_same, indicator_ne _ ne] at atA
  exact nonzero atA

@[simp] theorem indicator_ne_zero {α : Type*} {n : ℕ} (a : α) (nonzero : n ≠ 0) :
    indicator a n ≠ 0 := by
  intro dead
  have h := congrFun dead a
  rw [indicator_same, Pi.zero_apply] at h
  exact nonzero h

theorem indicator_add_eq {α : Type*} {r s : ℕ} (hr : 0<r) (hs : 0<s) (a b p : α) :
    indicator a r + indicator b s = indicator p (r+s) ↔ a=p ∧ b=p := by
  constructor
  · intro eq
    constructor
    · by_contra ne
      have e := congrFun eq a
      rw [Pi.add_apply, indicator_same, indicator_ne _ ne] at e
      omega
    · by_contra ne
      have e := congrFun eq b
      rw [Pi.add_apply, indicator_same, indicator_ne _ ne] at e
      omega
  · rintro ⟨ha,hb⟩
    subst a; subst b
    funext x
    by_cases hx : x=p
    · subst x
      simp
    · simp [indicator, hx]

def tagTotal (a : Vars σ τ ω → ℕ) := ∑ z, tagPart a z
def pureTotal (a : Vars σ τ ω → ℕ) := ∑ w, purePart a w

omit [Fintype σ] [Fintype ω] in
@[simp] theorem tagTotal_combine (u : σ → ℕ) (t : τ → ℕ) (p : ω → ℕ) :
    tagTotal (combine u t p) = ∑ z, t z := rfl

omit [Fintype σ] [Fintype τ] in
@[simp] theorem pureTotal_combine (u : σ → ℕ) (t : τ → ℕ) (p : ω → ℕ) :
    pureTotal (combine u t p) = ∑ w, p w := rfl

theorem traceValues_zero_of_totals {d : ℕ} (terms : τ → σ → ℕ)
    (coeff : τ → K) (pureCoeff : ω → K) (a : Exponent (Vars σ τ ω) d)
    (notTag : ¬(tagTotal a.val=1 ∧ pureTotal a.val=0))
    (notPure : ¬(tagTotal a.val=0 ∧ pureTotal a.val=d)) :
    traceValues terms coeff pureCoeff a = 0 := by
  by_contra nonzero
  rcases support_of_trace_nonzero terms coeff pureCoeff a nonzero with ⟨z,h⟩ | ⟨p,h⟩
  · apply notTag
    rw [h, tagTarget]; simp
  · apply notPure
    rw [h, pureTarget]; simp

/-- In the one-tag case the entry is precisely the tagged coefficient if
and only if the old exponents add to that tag's old term. -/
theorem traceValues_on_tag {d : ℕ} (terms : τ → σ → ℕ) (coeff : τ → K) (pureCoeff : ω → K)
    (a : Exponent (Vars σ τ ω) d) (z : τ) (u : σ → ℕ)
    (normal : a.val=combine u (indicator z 1) 0) :
    traceValues terms coeff pureCoeff a = (if u=terms z then coeff z else 0) := by
  classical
  rw [traceValues, normal]
  have impossible (p : ω) : combine u (indicator z 1) 0 ≠ pureTarget d p := by
    intro eq
    exact indicator_ne_zero z one_ne_zero (congrArg tagPart eq)
  have zeroPure : (∑ p : ω, if combine u (indicator z 1) 0 = pureTarget d p then pureCoeff p else 0) = 0 :=
    Finset.sum_eq_zero (fun p _ => ite_eq_right (impossible p))
  rw [zeroPure, add_zero, Finset.sum_eq_single z]
  · simp [tagTarget, combine_eq_iff]
  · intro j _ diff
    apply ite_eq_right
    intro e
    apply diff.symm
    exact indicator_injective one_ne_zero (congrArg tagPart e)
  · simp

/-- Only equal pure-power labels can contribute to the pure diagonal. -/
theorem traceValues_on_purePair {d r s : ℕ} (hr : 0<r) (hs : 0<s) (hd : d=r+s)
    (terms : τ → σ → ℕ) (coeff : τ → K) (pureCoeff : ω → K)
    (a : Exponent (Vars σ τ ω) d) (x y : ω)
    (normal : a.val=combine 0 0 (indicator x r+indicator y s)) :
    traceValues terms coeff pureCoeff a = (by classical exact if y=x then pureCoeff y else 0) := by
  classical
  rw [traceValues,normal]
  have impossible (z : τ) : combine 0 0 (indicator x r+indicator y s) ≠ tagTarget terms z := by
    intro eq
    exact indicator_ne_zero z one_ne_zero (congrArg tagPart eq).symm
  have zeroTag : (∑ z : τ, if combine 0 0 (indicator x r+indicator y s) = tagTarget terms z then coeff z else 0) = 0 :=
    Finset.sum_eq_zero (fun z _ => ite_eq_right (impossible z))
  rw [zeroTag, zero_add]
  have atIndex (w : ω) :
      combine (σ:=σ) (τ:=τ) 0 0 (indicator x r+indicator y s) = pureTarget d w ↔ x=w ∧ y=w := by
    rw [pureTarget, combine_eq_iff, hd]
    simp only [true_and, indicator_add_eq hr hs]
  simp_rw [atIndex]
  rw [Finset.sum_eq_single y]
  · by_cases eq : x=y
    · subst x; simp
    · simp [eq, Ne.symm eq]
  · intro j _ diff
    exact ite_eq_right (fun h => diff h.2.symm)
  · simp


theorem tagTotal_exponentSum {d r : ℕ} (within : r≤d)
    (a : Exponent (Vars σ τ ω) r) (b : Exponent (Vars σ τ ω) (d-r)) :
    tagTotal (exponentSum within a b).val = tagTotal a.val+tagTotal b.val := by
  simp only [tagTotal, tagPart, exponentSum, Finset.sum_add_distrib]

theorem pureTotal_exponentSum {d r : ℕ} (within : r≤d)
    (a : Exponent (Vars σ τ ω) r) (b : Exponent (Vars σ τ ω) (d-r)) :
    pureTotal (exponentSum within a b).val = pureTotal a.val+pureTotal b.val := by
  simp only [pureTotal, purePart, exponentSum, Finset.sum_add_distrib]

/-- Entry-by-entry identification of the active matrix with the three
blocks whose ranks were calculated independently. -/
theorem activeMatrix_eq_reduced {d r : ℕ} (within : r ≤ d) (hr : 0<r) (hs : 0<d-r)
    (terms : τ → σ → ℕ) (coeff : τ → K) (pureCoeff : ω → K) :
    (traceMatrix within (traceValues terms coeff pureCoeff)).submatrix (activeRowRep hs) (activeRep hr) =
      reducedPairing terms coeff pureCoeff r (d-r) := by
  classical
  apply Matrix.ext
  intro b a
  rcases b with ⟨z,b⟩ | b | w <;> rcases a with a | ⟨z',a⟩ | w'
  · change traceValues terms coeff pureCoeff _ = cross terms coeff r (d-r-1) (z,b) a
    rw [cross_apply]
    apply traceValues_on_tag
    change (fun x => combine a.val 0 0 x+combine b.val (indicator z 1) 0 x) = _
    rw [combine_add, zero_add, add_zero]
    rfl
  · change traceValues terms coeff pureCoeff _ = 0
    apply traceValues_zero_of_totals
    all_goals
      rw [tagTotal_exponentSum, pureTotal_exponentSum]
      simp [activeRep, activeRowRep]
  · change traceValues terms coeff pureCoeff _ = 0
    apply traceValues_zero_of_totals
    all_goals
      rw [tagTotal_exponentSum, pureTotal_exponentSum]
      simp [activeRep, activeRowRep]
    all_goals omega
  · change traceValues terms coeff pureCoeff _ = 0
    apply traceValues_zero_of_totals
    all_goals
      rw [tagTotal_exponentSum, pureTotal_exponentSum]
      simp [activeRep, activeRowRep]
    all_goals omega
  · change traceValues terms coeff pureCoeff _ = cross terms coeff (d-r) (r-1) (z',a) b
    rw [cross_apply]
    apply traceValues_on_tag
    change (fun x => combine a.val (indicator z' 1) 0 x+combine b.val 0 0 x) = _
    rw [combine_add, add_zero, add_zero, add_comm a.val b.val]
    rfl
  · change traceValues terms coeff pureCoeff _ = 0
    apply traceValues_zero_of_totals
    all_goals
      rw [tagTotal_exponentSum, pureTotal_exponentSum]
      simp [activeRep, activeRowRep]
    all_goals omega
  · change traceValues terms coeff pureCoeff _ = 0
    apply traceValues_zero_of_totals
    all_goals
      rw [tagTotal_exponentSum, pureTotal_exponentSum]
      simp [activeRep, activeRowRep]
    all_goals omega
  · change traceValues terms coeff pureCoeff _ = 0
    apply traceValues_zero_of_totals
    all_goals
      rw [tagTotal_exponentSum, pureTotal_exponentSum]
      simp [activeRep, activeRowRep]
    all_goals omega
  · change traceValues terms coeff pureCoeff _ = Matrix.diagonal pureCoeff w w'
    rw [Matrix.diagonal_apply]
    apply traceValues_on_purePair hr hs (by omega : d=r+(d-r))
    change (fun x => combine 0 0 (indicator w' r) x + combine 0 0 (indicator w (d-r)) x) = _
    simp only [combine_add, zero_add]

/-- Actual apolar degree-r dimension for the tagged monomial trace,
with no rank premise and no genericity assumption. -/
theorem apolar_degree_eq_tagged_shadows {d r : ℕ} (within : r ≤ d) (hr : 0<r) (hs : 0<d-r)
    (terms : τ → σ → ℕ) (coeff : τ → K) (pureCoeff : ω → K)
    (coeffNonzero : ∀ z, coeff z ≠ 0) (pureNonzero : ∀ w, pureCoeff w ≠ 0)
    (degree : ∀ z, (∑ x, terms z x) = d-1) :
    finrank K (InverseSystemQuotient.quotientPiece
      (ApolarTrace.apolarIdeal (traceFromValues (d:=d) (traceValues terms coeff pureCoeff))) r) =
      Fintype.card (TaggedDivisor terms r)+Fintype.card (TaggedDivisor terms (d-r))+Fintype.card ω := by
  rw [apolar_quotientPiece_eq_traceMatrix_rank within,
    ← fullMatrix_rank_eq_active within hr hs terms coeff pureCoeff,
    activeMatrix_eq_reduced within hr hs,
    reducedPairing_rank terms coeff pureCoeff coeffNonzero pureNonzero hr hs]
  intro z
  rw [degree, show r+(d-r)-1=d-1 by omega]

end

end KiwiLean.R401.TaggedTraceShape
