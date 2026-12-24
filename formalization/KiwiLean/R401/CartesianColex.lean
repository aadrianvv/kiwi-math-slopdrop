module

public import KiwiLean.R401.CartesianNewtonRank
public import KiwiLean.R401.ColexRealizationShadow
public import KiwiLean.R401.ColexCompressionCapacity

@[expose] public section

/-!
# R401 §6: from colex growth to the trimmed Cartesian exponent set

Take all extensions by largest factors of the first n monomials in
degree i. Their lower shadow is exactly the original prefix, and
their total number is the iterated Macaulay raise to degree j.
Dehomogenize by dropping the exponents of y: a colex prefix becomes
a genuine downward-closed set, and the count through degree i is
the degree-i shadow. Delete maximal-degree exponents one at a time
above degree i to reach every prescribed cardinality in the upper
interval without losing any low term.
-/

namespace KiwiLean.R401.CartesianColex

open scoped BigOperators
open ColexShadow Monomial ColexRealizationShadow ColexCompressionCapacity
open CartesianNewton CartesianNewtonRank

noncomputable section

variable {v r D : ℕ}

/-- Drop the y exponent while retaining the other coordinates. Here
there are v+1 non-y letters so the total alphabet has v+2 letters. -/
def dehomExponent (w : Monomial (v+1) D) : CartesianNewton.Exponent (Fin (v+1)) :=
  Finsupp.equivFunOnFinite.symm (fun i => w.exponent i.succ)

@[simp] theorem dehomExponent_apply (w : Monomial (v+1) D) (i : Fin (v+1)) :
    dehomExponent w i = w.exponent i.succ := rfl

theorem dehomExponent_degree (w : Monomial (v+1) D) :
    (dehomExponent w).degree = w.weight := by
  rw [Finsupp.degree_eq_sum]
  simp only [dehomExponent_apply]
  have total := sum_exponent w
  rw [Fin.sum_univ_succ] at total
  have split := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin D))) (fun i => w.factor i=0)
  change w.exponent 0 + w.weight = (Finset.univ : Finset (Fin D)).card at split
  rw [Finset.card_univ,Fintype.card_fin] at split
  omega

theorem dehomExponent_injective : Function.Injective (@dehomExponent v D) := by
  intro a b same
  apply eq_of_exponents_eq
  funext i
  have exponents (i : Fin (v+1)) : a.exponent i.succ = b.exponent i.succ :=
    congrArg (fun p : CartesianNewton.Exponent (Fin (v+1)) => p i) same
  induction i using Fin.cases with
  | succ i => exact exponents i
  | zero =>
    have totA := sum_exponent a
    have totB := sum_exponent b
    rw [Fin.sum_univ_succ] at totA totB
    simp only [exponents] at totA
    omega

/-- The unique y-homogenization of a given exponent through degree D. -/
def homogenizeExponent (b : CartesianNewton.Exponent (Fin (v+1))) (fits : b.degree ≤ D) :
    Monomial (v+1) D :=
  (exponentEquiv (v+1) D).symm
    ⟨Fin.cases (D-b.degree) (fun i => b i), by
      rw [Fin.sum_univ_succ]
      change D-b.degree + ∑ i, b i = D
      rw [← Finsupp.degree_eq_sum,Nat.sub_add_cancel fits]⟩

theorem exponent_homogenizeExponent (b : CartesianNewton.Exponent (Fin (v+1))) (fits : b.degree ≤ D)
    (i : Fin (v+2)) :
    (homogenizeExponent b fits).exponent i = Fin.cases (D-b.degree) (fun i => b i) i := by
  change (exponentEquiv (v+1) D (homogenizeExponent b fits)).val i = _
  rw [homogenizeExponent,Equiv.apply_symm_apply]

theorem dehomExponent_homogenize (b : CartesianNewton.Exponent (Fin (v+1))) (fits : b.degree ≤ D) :
    dehomExponent (homogenizeExponent b fits) = b := by
  ext i
  rw [dehomExponent_apply,exponent_homogenizeExponent]
  rfl

theorem dehomExponent_padLeast (rD : r ≤ D) (w : Monomial (v+1) r) :
    dehomExponent (padLeast rD w) = dehomExponent w := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le rD
  ext i
  rw [dehomExponent_apply,dehomExponent_apply,exponent_padLeast]
  simp

/-- The actual finite order ideal obtained by making y equal to one. -/
def exponentSet (P : Finset (Monomial (v+1) D)) :
    Finset (CartesianNewton.Exponent (Fin (v+1))) :=
  P.map ⟨dehomExponent,dehomExponent_injective⟩

theorem exponentSet_card (P : Finset (Monomial (v+1) D)) : (exponentSet P).card = P.card :=
  Finset.card_map _

/-- The dehomogenized set of any down-closed colex segment is an
ordinary monomial order ideal. Divisibility into a retained monomial
keeps its least y-padded extension in the colex prefix. -/
theorem exponentSet_downward (P : Finset (Monomial (v+1) D))
    (lower : IsLowerSet (P : Set (Monomial (v+1) D))) : DownwardClosed (exponentSet P) := by
  classical
  intro a inSet b below
  obtain ⟨T,inP,rfl⟩ := Finset.mem_map.mp inSet
  change ∀ i, b i ≤ dehomExponent T i at below
  have totalLe : b.degree ≤ (dehomExponent T).degree := by
    rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum]
    exact Finset.sum_le_sum (fun i _ => below i)
  have Tdegree : (dehomExponent T).degree ≤ D := by
    rw [dehomExponent_degree]
    simpa only [weight,Fintype.card_fin] using
      (Finset.card_le_univ (Finset.univ.filter (fun i => T.factor i ≠ 0)))
  have fits : b.degree ≤ D := totalLe.trans Tdegree
  let p : Monomial (v+1) b.degree := homogenizeExponent b le_rfl
  have divides : FactorDivides p T := by
    apply (factorDivides_iff_exponent_le).mpr
    intro i
    change (homogenizeExponent b le_rfl).exponent i ≤ T.exponent i
    rw [exponent_homogenizeExponent]
    induction i using Fin.cases with
    | zero => simp
    | succ i => exact below i
  have before : padLeast fits p ≤ T :=
    (padLeast_le_iff fits).mpr (le_largestFactors_of_factorDivides fits divides)
  refine Finset.mem_map.mpr ⟨padLeast fits p,lower before inP,?_⟩
  change dehomExponent (padLeast fits p) = b
  rw [dehomExponent_padLeast]
  exact dehomExponent_homogenize b le_rfl

theorem low_exponentSet_card (rD : r ≤ D) (P : Finset (Monomial (v+1) D))
    (lower : IsLowerSet (P : Set (Monomial (v+1) D))) :
    (low (exponentSet P) r).card = (lowerShadowFinset r P).card := by
  classical
  have setEq : low (exponentSet P) r =
      (P.filter (fun w => w.weight ≤ r)).map ⟨dehomExponent,dehomExponent_injective⟩ := by
    ext a
    constructor
    · intro ha
      obtain ⟨inSet,inside⟩ := Finset.mem_filter.mp ha
      obtain ⟨T,inP,rfl⟩ := Finset.mem_map.mp inSet
      change (dehomExponent T).degree ≤ r at inside
      rw [dehomExponent_degree] at inside
      exact Finset.mem_map.mpr ⟨T,Finset.mem_filter.mpr ⟨inP,inside⟩,rfl⟩
    · intro ha
      obtain ⟨T,hT,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨inP,inside⟩ := Finset.mem_filter.mp hT
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_map.mpr ⟨T,inP,rfl⟩,?_⟩
      change (dehomExponent T).degree ≤ r
      rwa [dehomExponent_degree]
  rw [setEq,Finset.card_map]
  simpa only [Fintype.card_coe] using (Fintype.card_congr (shadowEquivWeightSlice rD P lower)).symm

/-- Every sufficiently large finite order ideal can be trimmed to the
specified cardinality by deleting maximal-degree terms above r, with
all exponent vectors of degree at most r kept verbatim. -/
theorem exists_trimmed (U : Finset (CartesianNewton.Exponent (Fin (v+1))))
    (closed : DownwardClosed U) (r s : ℕ) (lowSize : (low U r).card ≤ s) (size : s ≤ U.card) :
    ∃ V ⊆ U, DownwardClosed V ∧ low V r = low U r ∧ V.card = s := by
  classical
  have build (N : ℕ) : ∀ W : Finset (CartesianNewton.Exponent (Fin (v+1))), W.card=N →
      DownwardClosed W → (low W r).card≤s → s≤W.card →
      ∃ V ⊆ W, DownwardClosed V ∧ low V r = low W r ∧ V.card = s := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro W exactCard lower small big
      by_cases atSize : W.card=s
      · exact ⟨W,Finset.Subset.rfl,lower,rfl,atSize⟩
      have more : s<W.card := lt_of_le_of_ne big (Ne.symm atSize)
      obtain ⟨a,inW,maximal⟩ := Finset.exists_max_image W Finsupp.degree (Finset.card_pos.mp (by omega))
      have high : ¬ a.degree ≤ r := by
        intro aLow
        have all : low W r = W := Finset.filter_true_of_mem (fun b hb => (maximal b hb).trans aLow)
        rw [all] at small
        omega
      let W' := W.erase a
      have lower' : DownwardClosed W' := by
        intro b bIn c below
        obtain ⟨different, bInW⟩ := Finset.mem_erase.mp bIn
        refine Finset.mem_erase.mpr ⟨?_,lower b bInW c below⟩
        rintro rfl
        exact (not_lt_of_ge (maximal b bInW)) (degree_lt_of_pointwise_le_of_ne below (Ne.symm different))
      have unchanged : low W' r = low W r := by
        change (W.erase a).filter (fun b => b.degree ≤ r) = W.filter (fun b => b.degree ≤ r)
        rw [Finset.filter_erase,Finset.erase_eq_of_notMem]
        exact fun h => high (Finset.mem_filter.mp h).2
      have smaller : W'.card=W.card-1 := Finset.card_erase_of_mem inW
      obtain ⟨V,sub,lowerV,lowV,cardV⟩ := ih W'.card (by omega) W' rfl lower'
        (by rwa [unchanged]) (by omega)
      exact ⟨V,sub.trans (Finset.erase_subset _ _),lowerV,lowV.trans unchanged,cardV⟩
  exact build U.card U rfl closed lowSize size

/-- Iteration of the exact checked Macaulay raising operation from
degree i through degree i+steps. -/
def iteratedRaise (i : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | steps+1, n => macaulayRaise (i+steps) (iteratedRaise i steps n)

theorem blockCapacity_eq_iteratedRaise (i steps n : ℕ) (positive : 0 < i)
    (fits : n ≤ Fintype.card (Monomial v i)) :
    blockCapacity (v := v) (Nat.le_add_right i steps) n = iteratedRaise i steps n := by
  induction steps with
  | zero =>
    exact blockCapacity_self n fits
  | succ steps ih =>
    rw [blockCapacity_succ (Nat.le_add_right i steps) (positive.trans_le (Nat.le_add_right i steps)),
      ih]
    rfl

/-- Every term of the original block prefix reappears as a genuine
divisor of its least extension, so the original shadow is exact. -/
theorem shadow_liftedBlocks_eq {i j : ℕ} (ij : i ≤ j)
    {B : Finset (Monomial v i)} (lower : IsLowerSet (B : Set (Monomial v i))) :
    lowerShadowFinset i (liftedBlocks ij B) = B := by
  apply Finset.Subset.antisymm
  · exact (lowerShadowFinset_subset_iff ij _ lower).2 (Finset.Subset.rfl)
  · intro p hp
    apply (mem_lowerShadowFinset _ _).mpr
    refine ⟨padLeast ij p,(mem_liftedBlocks ij B _).mpr (by simpa),?_⟩
    simpa using largestFactors_divides ij (padLeast ij p)

/-- For any size s in the source's upper interval, construct a finite
downward-closed exponent set of size s with exactly n terms through
degree i, and all terms of degree at most j. -/
theorem exists_upper_exponentSet {i n steps s : ℕ} (iPos : 0 < i)
    (ns : n ≤ s) (upper : s ≤ iteratedRaise i steps n) :
    ∃ U : Finset (CartesianNewton.Exponent (Fin (n+1))), DownwardClosed U ∧
      (low U i).card = n ∧ U.card = s ∧ ∀ a ∈ U, a.degree ≤ i+steps := by
  classical
  have fit : n ≤ Fintype.card (Monomial (n+1) i) :=
    (by omega : n ≤ (n+1)+1).trans (letters_le_card_monomials (n+1) iPos)
  let ij := Nat.le_add_right i steps
  let B := initialPrefix (n+1) i n
  let P := liftedBlocks ij B
  let U := exponentSet P
  have lowerB : IsLowerSet (B : Set (Monomial (n+1) i)) := initialPrefix_lower _ _ _
  have lowerP : IsLowerSet (P : Set (Monomial (n+1) (i+steps))) := liftedBlocks_lower ij lowerB
  have lowCount : (low U i).card = n := by
    rw [low_exponentSet_card ij P lowerP,shadow_liftedBlocks_eq ij lowerB,card_initialPrefix fit]
  have count : U.card = iteratedRaise i steps n := by
    rw [exponentSet_card]
    exact blockCapacity_eq_iteratedRaise i steps n iPos fit
  obtain ⟨V,sub,closed,keep,exactSize⟩ :=
    exists_trimmed U (exponentSet_downward P lowerP) i s (lowCount.trans_le ns) (upper.trans_eq count.symm)
  refine ⟨V,closed,by rwa [keep],exactSize,?_⟩
  intro a ha
  have inU := sub ha
  obtain ⟨T,_,rfl⟩ := Finset.mem_map.mp inU
  change (dehomExponent T).degree ≤ _
  rw [dehomExponent_degree]
  simpa only [weight,Fintype.card_fin] using
    (Finset.card_le_univ (Finset.univ.filter (fun i => T.factor i ≠ 0)))

end

end KiwiLean.R401.CartesianColex
