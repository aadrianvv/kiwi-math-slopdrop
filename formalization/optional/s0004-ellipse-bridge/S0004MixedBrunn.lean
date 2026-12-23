import AFEquality.OrdinaryInequality
import AFEquality.EqualityCriterion
import KiwiLean.S0004.AFInterpolation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Multiset.Basic

/-! Repeated-slot Brunn–Minkowski for *the polarized volume itself*. The only
geometric inequality invoked is XTT's ordinary Alexandrov–Fenchel theorem;
there is no hypothesis asserting AF, multinomial expansion, or root concavity.
A genuine positive containment of two bodies propagates positivity to all
intermediate coefficients without requiring the mixed areas of flat squares to
be approximated by full-dimensional bodies. -/
namespace KiwiLean.S0004
open Set AFEquality
open scoped Pointwise
noncomputable section

variable {d : ℕ}

/-- The order-independent list of direction arguments. The helper is defined
also off the proper cardinality; all geometric lemmas impose the true dimension. -/
def bagMV (s : Multiset (Body d)) : ℝ := volumeDifferences s.toList 0 / d.factorial

lemma bagMV_list (l : List (Body d)) : bagMV (l : Multiset (Body d)) = volumeDifferences l 0 / d.factorial := by
  unfold bagMV
  rw [volumeDifferences_perm (Multiset.coe_eq_coe.mp (Multiset.coe_toList (l : Multiset (Body d))))]

lemma bagMV_ofFn (f : Fin d → Body d) : bagMV (d := d) (List.ofFn f : Multiset (Body d)) = mixedVolume f :=
  bagMV_list (List.ofFn f)

private lemma listOf_card {α : Type*} (s : Multiset α) {k : ℕ} (h : s.card = k) :
    ∃ f : Fin k → α, ((List.ofFn f : List α) : Multiset α) = s := by
  subst k
  let f (i : Fin s.card) : α := s.toList.get (Fin.cast s.length_toList.symm i)
  refine ⟨f,?_⟩
  have he : List.ofFn f = s.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [f]
  rw [he,Multiset.coe_toList]

private lemma bagMV_pair_eq {k : ℕ} (X Y : Body (k+2)) (f : Fin k → Body (k+2)) :
    bagMV ({X} + {Y} + (List.ofFn f : Multiset (Body (k+2)))) = afVolume X Y f := by
  change _ = mixedVolume (Fin.cons X (Fin.cons Y f))
  rw [← bagMV_ofFn,List.ofFn_cons,List.ofFn_cons]
  congr 1

/-- The adjacent AF comparison is true on genuine bags, including flat bodies. -/
lemma bagMV_AF (X Y : Body d) (s : Multiset (Body d)) (h : s.card + 2 = d) :
    bagMV ({X}+{X}+s) * bagMV ({Y}+{Y}+s) ≤ bagMV ({X}+{Y}+s)^2 := by
  obtain ⟨k,hd⟩ : ∃ k, d=k+2 := ⟨s.card,h.symm⟩
  subst d
  obtain ⟨f,he⟩ := listOf_card s (show s.card = k by omega)
  rw [← he,bagMV_pair_eq,bagMV_pair_eq,bagMV_pair_eq]
  exact alexandrov_fenchel k X Y f

lemma bagMV_mono (X Y : Body d) (s : Multiset (Body d)) (h : s.card+1=d)
    (hXY : (X : Set (Space d)) ⊆ Y) : bagMV ({X}+s) ≤ bagMV ({Y}+s) := by
  obtain ⟨k,hd⟩ : ∃ k, d=k+1 := ⟨s.card,h.symm⟩
  subst d
  obtain ⟨f,he⟩ := listOf_card s (show s.card = k by omega)
  have H (K : Body (k+1)) : bagMV ({K}+s) = mixedVolume (Fin.cons K f) := by
    rw [← bagMV_ofFn,List.ofFn_cons,← he]
    rfl
  rw [H,H]
  exact mixedVolume_mono_of_area (mixedAreaMeasure_represents f) hXY

/-- A positive combination in one direction argument splits linearly. This
uses the *proved* mixed-area representation rather than an assumed multilinear axiom. -/
lemma bagMV_weighted_head (X Y : Body d) (s : Multiset (Body d)) (h : s.card+1=d) (hd : 2≤d)
    {c e : ℝ} (hc : 0≤c) (he : 0≤e) :
    bagMV ({c • X+e • Y}+s) = c*bagMV ({X}+s)+e*bagMV ({Y}+s) := by
  obtain ⟨k,hk⟩ : ∃ k, d=k+2 := ⟨d-2,by omega⟩
  subst d
  obtain ⟨g,hg⟩ := listOf_card s (show s.card=k+1 by omega)
  let W := g 0
  let f := Fin.tail g
  have tail : s = {W} + ((List.ofFn f : List _) : Multiset _) := by
    rw [← hg,List.ofFn_succ]
    rfl
  have H (K : Body (k+2)) : bagMV ({K}+s) = afVolume K W f := by rw [tail,← add_assoc,bagMV_pair_eq]
  rw [H,H,H,afVolume_perturb (mixedAreaMeasure_represents _) _ _ he]
  have zero : afVolume (0 : Body (k+2)) W f = 0 := by
    exact mixedVolume_point (Ks := Fin.cons 0 (Fin.cons W f)) 0 0 rfl
  have scale := afVolume_perturb (mixedAreaMeasure_represents (Fin.cons W f)) (0 : Body (k+2)) X hc
  rw [zero_add,zero,zero_add] at scale
  rw [scale]

private lemma bagCard_repeat {α : Type*} (A : α) (m : ℕ) : (m • ({A} : Multiset α)).card = m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul,Multiset.card_add,ih,Multiset.card_singleton]

/-- `j` copies of the second body replace `j` copies of the first. -/
def mixedRow (X Y : Body d) (T : Multiset (Body d)) (m j : ℕ) : ℝ :=
  bagMV ((m-j) • {X}+j • {Y}+T)

lemma mixedRow_AF (X Y : Body d) (T : Multiset (Body d)) {m : ℕ} (h : m+T.card=d)
    (j : ℕ) (hj : j+2≤m) :
    mixedRow X Y T m j * mixedRow X Y T m (j+2) ≤ (mixedRow X Y T m (j+1))^2 := by
  let s : Multiset (Body d) := (m-(j+2)) • {X} + j • {Y} + T
  have hs : s.card+2=d := by simp only [s,Multiset.card_add,bagCard_repeat]; omega
  have h0 : mixedRow X Y T m j = bagMV ({X}+{X}+s) := by
    unfold mixedRow s; congr 1
    rw [show m-j=(m-(j+2))+2 by omega,add_nsmul,two_nsmul]; abel
  have h2 : mixedRow X Y T m (j+2) = bagMV ({Y}+{Y}+s) := by
    unfold mixedRow s; congr 1
    rw [show (j+2) • ({Y} : Multiset (Body d)) = j • {Y}+({Y}+{Y}) by rw [add_nsmul,two_nsmul]]; abel
  have h1 : mixedRow X Y T m (j+1) = bagMV ({X}+{Y}+s) := by
    unfold mixedRow s; congr 1
    rw [show m-(j+1)=(m-(j+2))+1 by omega,succ_nsmul,succ_nsmul]; abel
  rw [h0,h1,h2]
  exact bagMV_AF X Y s hs

/-- No interior-zero lapse in the AF sequence: each step dominates a positive
scalar times its predecessor, as a consequence of actual containment. -/
lemma mixedRow_pos (X Y : Body d) (T : Multiset (Body d)) {m : ℕ} (h : m+T.card=d) (hd : 2≤d)
    {c : ℝ} (hc : 0<c) (hcomp : (↑(c • X) : Set (Space d)) ⊆ Y)
    (h0 : 0<bagMV (m • {X}+T)) (j : ℕ) (hj : j≤m) : 0 < mixedRow X Y T m j := by
  induction j with
  | zero => simpa [mixedRow] using h0
  | succ j ih =>
    let s : Multiset (Body d) := (m-(j+1)) • {X}+j • {Y}+T
    have hs : s.card+1=d := by simp only [s,Multiset.card_add,bagCard_repeat]; omega
    have hX : mixedRow X Y T m j = bagMV ({X}+s) := by
      unfold mixedRow s; congr 1
      rw [show m-j=(m-(j+1))+1 by omega,succ_nsmul]; abel
    have hY : mixedRow X Y T m (j+1) = bagMV ({Y}+s) := by
      unfold mixedRow s; congr 1; rw [succ_nsmul]; abel
    have H := bagMV_weighted_head X X s hs hd hc.le (show (0:ℝ)≤0 by rfl)
    have hzero : (0 : ℝ) • X = 0 := SetLike.ext' (Set.zero_smul_set X.nonempty)
    simp only [hzero,add_zero,zero_mul] at H
    have hp := ih (by omega)
    rw [hX] at hp
    rw [hY]
    exact (mul_pos hc hp).trans_le ((le_of_eq H.symm).trans (bagMV_mono (c • X) Y s hs hcomp))

/-- Expand only one slot at a time. This avoids an auxiliary binomial theorem
about mixed volumes and permits a scalar prefactor in the induction. -/
private lemma bagMV_diagonal_bound (X Y : Body d) (c e a b : ℝ) (hc : 0≤c) (he : 0≤e)
    (hd : 2≤d) (m : ℕ) (T : Multiset (Body d)) (q : ℝ) (h : m+T.card=d)
    (hrow : ∀ j≤m, q*a^(m-j)*b^j ≤ mixedRow X Y T m j) :
    q*(c*a+e*b)^m ≤ bagMV (m • {c • X+e • Y}+T) := by
  induction m generalizing T q with
  | zero => simpa [mixedRow] using hrow 0 (Nat.zero_le _)
  | succ m ih =>
    let Z := c • X + e • Y
    have ha := ih ({X}+T) (q*a) (by simp; omega) (by
      intro j hj
      have H := hrow j (by omega)
      have hn : m+1-j=(m-j)+1 := by omega
      rw [hn,pow_succ] at H
      have eq : mixedRow X Y T (m+1) j = mixedRow X Y ({X}+T) m j := by
        unfold mixedRow; congr 1; rw [hn,succ_nsmul]; abel
      rw [eq] at H; simpa only [mul_assoc,mul_comm,mul_left_comm] using H)
    have hb := ih ({Y}+T) (q*b) (by simp; omega) (by
      intro j hj
      have H := hrow (j+1) (by omega)
      have hn : m+1-(j+1)=m-j := by omega
      rw [hn,pow_succ] at H
      have eq : mixedRow X Y T (m+1) (j+1) = mixedRow X Y ({Y}+T) m j := by
        unfold mixedRow; congr 1; rw [hn,succ_nsmul]; abel
      rw [eq] at H; simpa only [mul_assoc,mul_comm,mul_left_comm] using H)
    let s : Multiset (Body d) := m • {Z}+T
    have hs : s.card+1=d := by simp only [s,Multiset.card_add,bagCard_repeat]; omega
    have qZ : (m+1) • ({Z} : Multiset (Body d))+T = {Z}+s := by
      change _ = {Z} + (m • {Z} + T)
      rw [succ_nsmul]; ac_rfl
    have adj (W : Body d) : (m • ({Z} : Multiset (Body d))+({W}+T)) = {W}+s := add_left_comm _ _ _
    change _ ≤ bagMV ((m+1) • {Z}+T)
    rw [qZ,bagMV_weighted_head X Y s hs hd hc he]
    rw [← adj X,← adj Y]
    have H := add_le_add (mul_le_mul_of_nonneg_left ha hc) (mul_le_mul_of_nonneg_left hb he)
    exact (show q*(c*a+e*b)^(m+1) = c*(q*a*(c*a+e*b)^m)+e*(q*b*(c*a+e*b)^m) by ring).le.trans H

/-- The actual generalized Brunn–Minkowski inequality in power form, valid even
when all the fixed arguments are lower-dimensional. Positive endpoint roots and
one-sided comparability are the only nontriviality hypotheses. -/
theorem mixed_brunn_power (X Y : Body d) (T : Multiset (Body d)) {m : ℕ} (h : m+T.card=d) (hd : 2≤d)
    {δ : ℝ} (hδ : 0<δ) (hcomp : (↑(δ • X) : Set (Space d)) ⊆ Y)
    {a b c e :ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (he : 0≤e)
    (hX : a^m ≤ bagMV (m • {X}+T)) (hY : b^m ≤ bagMV (m • {Y}+T)) :
    (c*a+e*b)^m ≤ bagMV (m • {c • X+e • Y}+T) := by
  have hpos := mixedRow_pos X Y T h hd hδ hcomp ((pow_pos ha m).trans_le hX)
  have H := adjacent_AF_interpolation (mixedRow X Y T m) m hpos (mixedRow_AF X Y T h) ha hb
    (by simpa [mixedRow] using hX) (by simpa [mixedRow] using hY)
  simpa using bagMV_diagonal_bound X Y c e a b hc he hd m T 1 h (by simpa using H)

#print axioms mixed_brunn_power
end
end KiwiLean.S0004
