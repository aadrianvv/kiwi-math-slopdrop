module

public import KiwiLean.R401.PencilNecessity
public import KiwiLean.R401.ColexMacaulay

@[expose] public section

/-!
# R401 §§2–3: reduction of the pencil profile to Macaulay growth

Two concrete contraction-closed families govern the two sides of the
same profile. The low side uses kernels of multiplication by X and
their cumulative ranks; the high side uses the residual images directly.
The external Hilbert-growth theorem is an explicit hypothesis, not an axiom.
-/

namespace KiwiLean.R401.PencilMacaulayReduction

open scoped BigOperators
open Module KernelSection ConstantRankContraction PencilFiltration PencilHighDegrees
  GradedPencil GenericRankOpen PencilNecessity ColexShadow

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Multiplication by X to the a-th power on a fixed source space. -/
def powerImage (R : Submodule K A) (X : A) (a : ℕ) : Submodule K A :=
  R.map (LinearMap.mulLeft K (X^a))

@[simp] theorem powerImage_zero (R : Submodule K A) (X : A) : powerImage R X 0 = R := by
  rw [powerImage, pow_zero]
  have oneMap : LinearMap.mulLeft K (1 : A) = LinearMap.id := by
    ext u
    simp
  rw [oneMap, Submodule.map_id]

theorem powerImage_map_succ (R : Submodule K A) (X : A) (a : ℕ) :
    (powerImage R X a).map (LinearMap.mulLeft K X) = powerImage R X (a+1) := by
  rw [powerImage, powerImage, ← Submodule.map_comp]
  congr 1
  ext u
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, pow_succ', mul_assoc]

/-- The next residual image is exactly the kernel of X on the previous image. -/
theorem residualImage_succ_eq_powerImage_inf (R : Submodule K A) (X : A) (a : ℕ) :
    residualImage K R X (a+1) = powerImage R X a ⊓ (LinearMap.mulLeft K X).ker := by
  ext y
  rw [residualImage, Nat.add_sub_cancel]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨w,hw.1,rfl⟩, LinearMap.mem_ker.mpr ?_⟩
    have eq : X^(a+1)*w=0 := LinearMap.mem_ker.mp hw.2
    simpa only [LinearMap.mulLeft_apply, pow_succ', mul_assoc] using eq
  · rintro ⟨⟨w,hw,eq⟩,hy⟩
    refine ⟨w, ⟨hw, LinearMap.mem_ker.mpr ?_⟩, eq⟩
    have vanishes : X*y=0 := LinearMap.mem_ker.mp hy
    rw [← eq] at vanishes
    simpa only [LinearMap.mulLeft_apply, pow_succ', mul_assoc] using vanishes

/-- The image map T(l+1)→T(l) is surjective, with the stated residual kernel. -/
theorem residualImage_finrank_succ [FiniteDimensional K A] (R : Submodule K A)
    (X : A) (a : ℕ) :
    finrank K (residualImage K R X (a+1)) + finrank K (powerImage R X (a+1)) =
      finrank K (powerImage R X a) := by
  let T := powerImage R X a
  let f := (LinearMap.mulLeft K X).domRestrict T
  have image : f.range = powerImage R X (a+1) := by
    rw [show f = (LinearMap.mulLeft K X).domRestrict T from rfl, LinearMap.range_domRestrict]
    exact powerImage_map_succ R X a
  have kernel : f.ker.map T.subtype = residualImage K R X (a+1) := by
    rw [residualImage_succ_eq_powerImage_inf]
    ext u
    constructor
    · rintro ⟨⟨w,hw⟩, hz, rfl⟩
      exact ⟨hw, hz⟩
    · rintro ⟨hu, hz⟩
      exact ⟨⟨u,hu⟩,hz,rfl⟩
  have dimKer : finrank K f.ker = finrank K (residualImage K R X (a+1)) := by
    rw [← Submodule.finrank_map_subtype_eq T, kernel]
  have rankNullity := LinearMap.finrank_range_add_finrank_ker f
  rw [image, dimKer] at rankNullity
  simpa only [T, add_comm] using rankNullity

/-- The actual K_l from §2, zero above its source degree. -/
def lowSlices (R : Submodule K A) (X : A) (m l : ℕ) : Submodule K A :=
  if l ≤ m then residualImage K R X (m+1-l) else ⊥

theorem lowSlices_eq_residual (R : Submodule K A) (X : A) {m l : ℕ} (inside : l ≤ m) :
    lowSlices R X m l = residualImage K R X (m+1-l) :=
  ite_eq_left inside

theorem lowSlices_eq_kernel (R : Submodule K A) (X : A) {m l : ℕ} (inside : l ≤ m) :
    lowSlices R X m l = powerImage R X (m-l) ⊓ (LinearMap.mulLeft K X).ker := by
  rw [lowSlices_eq_residual R X inside, show m+1-l=m-l+1 by omega,
    residualImage_succ_eq_powerImage_inf]

theorem lowSlices_eq_bot (R : Submodule K A) (X : A) {m l : ℕ} (beyond : m < l) :
    lowSlices R X m l = ⊥ :=
  ite_eq_right (not_le_of_gt beyond)

/-- Cumulative dimensions of K_l are exactly the ranks of the X-images.
At l=0 all of T_0 is killed by the next multiplication. -/
theorem lowSlices_cumulative_finrank [FiniteDimensional K A] (R : Submodule K A) (X : A) (m : ℕ)
    (killed : powerImage R X m ≤ (LinearMap.mulLeft K X).ker) {l : ℕ} (inside : l ≤ m) :
    (∑ a ∈ Finset.range (l+1), finrank K (lowSlices R X m a)) =
      finrank K (powerImage R X (m-l)) := by
  induction l with
  | zero =>
    rw [Finset.sum_range_one, lowSlices_eq_kernel R X (Nat.zero_le m), Nat.sub_zero,
      inf_eq_left.mpr killed]
  | succ l ih =>
    have prev : l ≤ m := by omega
    have count := residualImage_finrank_succ R X (m-(l+1))
    rw [show m-(l+1)+1=m-l by omega] at count
    rw [Finset.sum_range_succ, ih prev, lowSlices_eq_residual R X inside,
      show m+1-(l+1)=m-l by omega]
    omega

/-- The dimension of an image of multiplication, in its matrix form. -/
theorem rank_multiplication_power {u v : Type*} [Fintype u] [Fintype v]
    [DecidableEq u] [DecidableEq v] {R : Submodule K A} (e : Basis u K A)
    (rBasis : Basis v K R) (X : A) (a : ℕ) :
    (multiplicationMatrix e X ^ a * LinearMap.toMatrix rBasis e R.subtype).rank =
      finrank K (powerImage R X a) := by
  have expanded : multiplicationMatrix e X ^ a * LinearMap.toMatrix rBasis e R.subtype =
      LinearMap.toMatrix rBasis e ((LinearMap.mulLeft K (X ^ a)).comp R.subtype) :=
    (restrictedPencil_at_zero (multiplicationMatrix e X) (multiplicationMatrix e X)
      (LinearMap.toMatrix rBasis e R.subtype) a).symm.trans (gradedPencilMatrix_at_zero e rBasis X X a)
  rw [expanded, Matrix.rank_eq_finrank_range_toLin _ e rBasis, Matrix.toLin_toMatrix]
  change finrank K ((LinearMap.mulLeft K (X ^ a)).domRestrict R).range = _
  rw [LinearMap.range_domRestrict]
  rfl

/-- Maximal actual ranks in a degree-one space give every needed
generic-rank statement along the corresponding lines. -/
theorem pencil_rank_of_maximal [Infinite K] {u v : Type*} [Fintype u] [Fintype v]
    [DecidableEq u] [DecidableEq v] {R V : Submodule K A} (e : Basis u K A)
    (rBasis : Basis v K R) {X : A} (hX : X ∈ V) (a : ℕ)
    (maximal : ∀ Y ∈ V, finrank K (powerImage R Y a) ≤ finrank K (powerImage R X a)) :
    ∀ Y ∈ V, (fractionMatrix (gradedPencilMatrix e rBasis X Y a)).rank ≤
      (matrixCoeff (gradedPencilMatrix e rBasis X Y a) 0).rank := by
  intro Y hY
  apply generic_rank_le_of_evaluation_bound
  intro s
  rw [eval_gradedPencilMatrix, gradedPencilMatrix, restrictedPencil_at_zero]
  simp only [rank_multiplication_power]
  exact maximal _ (V.add_mem hX (V.smul_mem s hY))

/-- Contraction-by-V maps each K_(l+1) into K_l, including the zero tail. -/
theorem lowSlices_mul_succ_le [Infinite K] [FiniteDimensional K A]
    (R V : Submodule K A) {X : A} (hX : X ∈ V) (m : ℕ)
    (scalar : ∀ a, 0 < a → a ≤ m → (a : K) ≠ 0)
    (maximal : ∀ a ≤ m, ∀ Y ∈ V, finrank K (powerImage R Y a) ≤ finrank K (powerImage R X a))
    (l : ℕ) : V * lowSlices R X m (l+1) ≤ lowSlices R X m l := by
  by_cases next : l+1 ≤ m
  · have here : l ≤ m := by omega
    rw [lowSlices_eq_residual R X next, lowSlices_eq_residual R X here,
      show m+1-(l+1)=m-l by omega, show m+1-l=m-l+1 by omega]
    have positive : 0 < m-l := by omega
    have am : m-l ≤ m := Nat.sub_le _ _
    exact residualImage_mul_le_next_of_genericRank K (Module.finBasis K A) (Module.finBasis K R)
      V X positive (scalar _ positive am)
      (pencil_rank_of_maximal (Module.finBasis K A) (Module.finBasis K R) hX _ (maximal _ am))
  · rw [lowSlices_eq_bot R X (by omega : m<l+1), Submodule.mul_bot]
    exact bot_le


/-- The actual inverse-system pieces in complementary degrees. Above d
there is no corresponding degree, so those pieces vanish. -/
structure ClosedSlices {d : ℕ} (S : GradedSource K A d) (E : ℕ → Submodule K A) : Prop where
  graded : ∀ l, E l ≤ S.piece (d-l)
  exhausted : ∀ l, d < l → E l = ⊥
  contracts : ∀ l, S.piece 1 * E (l+1) ≤ E l

/-- Hilbert entries before or after one free variable is adjoined. -/
def sliceHilbert (E : ℕ → Submodule K A) (oneFreeVariable : Bool) (l : ℕ) : ℕ :=
  if oneFreeVariable then ∑ a ∈ Finset.range (l+1), finrank K (E a)
  else finrank K (E l)

/-- The external Macaulay input used here, in inverse-system form:
apply Hilbert growth to the homogeneous quotient defined by the
annihilator of E, with either zero or one extra free variable.
The homogeneous-quotient theorem and this general comparison to it
are not asserted in this file. -/
def InverseSystemMacaulay {d : ℕ} (S : GradedSource K A d) : Prop :=
  ∀ (E : ℕ → Submodule K A), ClosedSlices S E →
    ∀ (oneFreeVariable : Bool) (l : ℕ), 0 < l →
      sliceHilbert E oneFreeVariable (l+1) ≤ macaulayRaise l (sliceHilbert E oneFreeVariable l)

theorem lowSlices_closed [Infinite K] [FiniteDimensional K A] {d : ℕ} (S : GradedSource K A d)
    (R : Submodule K A) {X : A} (hX : X ∈ S.piece 1) {m : ℕ} (md : m ≤ d)
    (graded : R ≤ S.piece (d-m))
    (scalar : ∀ a, 0 < a → a ≤ m → (a : K) ≠ 0)
    (maximal : ∀ a ≤ m, ∀ Y ∈ S.piece 1,
      finrank K (powerImage R Y a) ≤ finrank K (powerImage R X a)) :
    ClosedSlices S (lowSlices R X m) := by
  constructor
  · intro l
    by_cases hl : l ≤ m
    · rw [lowSlices_eq_kernel R X hl]
      have incl := S.map_mulPower_le_piece R hX graded (m-l)
      rw [show d-m+(m-l)=d-l by omega] at incl
      exact inf_le_left.trans incl
    · rw [lowSlices_eq_bot R X (by omega : m<l)]
      exact bot_le
  · intro l beyond
    exact lowSlices_eq_bot R X (by omega)
  · exact lowSlices_mul_succ_le R (S.piece 1) hX m scalar maximal

/-- The actual top image is killed by X, because degree d+1 is zero. -/
theorem powerImage_top_killed {d : ℕ} (S : GradedSource K A d)
    (aboveTop : S.piece (d+1) = ⊥) (R : Submodule K A) {X : A} (hX : X ∈ S.piece 1)
    {m : ℕ} (md : m ≤ d) (graded : R ≤ S.piece (d-m)) :
    powerImage R X m ≤ (LinearMap.mulLeft K X).ker := by
  have incl := S.map_mulPower_le_piece R hX graded m
  rw [show d-m+m=d by omega] at incl
  intro u hu
  have next := S.piece_mul 1 d (Submodule.mul_mem_mul hX (incl hu))
  rw [show 1+d=d+1 by omega, aboveTop] at next
  exact LinearMap.mem_ker.mpr ((Submodule.mem_bot K).mp next)

/-- Use the actual R_a at and above m; below m use every contraction
of R_t. This is the high inverse system from §3. -/
def highSlices (R V : Submodule K A) (P : A) (t m D l : ℕ) : Submodule K A :=
  if l < m then residualImage K R P t * V^(m-l)
  else if l ≤ D then residualImage K R P (D+1-l)
  else ⊥

theorem highSlices_eq_contractions (R V : Submodule K A) (P : A) {t m D l : ℕ}
    (degree : D+1=m+t) (mD : m ≤ D) (inside : l ≤ m) :
    highSlices R V P t m D l = residualImage K R P t * V^(m-l) := by
  rcases lt_or_eq_of_le inside with hl | equal
  · exact ite_eq_left hl
  · subst l
    rw [highSlices, ite_eq_right (lt_irrefl _), ite_eq_left mD,
      show D+1-m=t by omega, Nat.sub_self, pow_zero, mul_one]

theorem highSlices_eq_residual (R V : Submodule K A) (P : A) {t m D l : ℕ}
    (lower : m ≤ l) (upper : l ≤ D) :
    highSlices R V P t m D l = residualImage K R P (D+1-l) := by
  rw [highSlices, ite_eq_right (not_lt_of_ge lower), ite_eq_left upper]

theorem highSlices_eq_bot (R V : Submodule K A) (P : A) {t m D l : ℕ}
    (mD : m ≤ D) (beyond : D < l) : highSlices R V P t m D l = ⊥ := by
  rw [highSlices, ite_eq_right (by omega : ¬l<m), ite_eq_right (not_le_of_gt beyond)]

theorem highSlices_mul_succ_le (R V : Submodule K A) (P : A) {t m D : ℕ}
    (degree : D+1=m+t) (mD : m ≤ D)
    (early : ∀ a, 0 < a → a < t → V * residualImage K R P a ≤ residualImage K R P (a+1))
    (l : ℕ) : V * highSlices R V P t m D (l+1) ≤ highSlices R V P t m D l := by
  by_cases nextLow : l+1 ≤ m
  · rw [highSlices_eq_contractions R V P degree mD nextLow,
      highSlices_eq_contractions R V P degree mD (by omega : l≤m)]
    apply le_of_eq
    calc
      _ = residualImage K R P t * (V^(m-(l+1))*V) := by ac_rfl
      _ = _ := by rw [← pow_succ, show m-(l+1)+1=m-l by omega]
  · by_cases nextHigh : l+1 ≤ D
    · rw [highSlices_eq_residual R V P (by omega : m≤l+1) nextHigh,
        highSlices_eq_residual R V P (by omega : m≤l) (by omega : l≤D),
        show D+1-l=(D+1-(l+1))+1 by omega]
      exact early _ (by omega) (by omega)
    · rw [highSlices_eq_bot R V P mD (by omega : D<l+1), Submodule.mul_bot]
      exact bot_le

theorem highSlices_closed {d : ℕ} (S : GradedSource K A d)
    {P : A} (hP : P ∈ S.piece 1) {i t m D : ℕ}
    (degree : D+1=m+t) (mD : m ≤ D) (complement : D=d-i) (id : i ≤ d)
    (early : ∀ a, 0 < a → a < t →
      S.piece 1 * residualImage K (S.piece i) P a ≤ residualImage K (S.piece i) P (a+1)) :
    ClosedSlices S (highSlices (S.piece i) (S.piece 1) P t m D) := by
  constructor
  · intro l
    by_cases hl : l ≤ m
    · rw [highSlices_eq_contractions _ _ _ degree mD hl, S.generated]
      have grade := S.piece_mul (i+(t-1)) (m-l)
      rw [show i+(t-1)+(m-l)=d-l by omega] at grade
      apply Submodule.mul_le.mpr
      intro u hu v hv
      exact grade (Submodule.mul_mem_mul (S.residual_le_piece hP i t hu) hv)
    · by_cases top : l ≤ D
      · rw [highSlices_eq_residual _ _ _ (by omega : m≤l) top]
        have grade := S.residual_le_piece hP i (D+1-l)
        rw [show i+(D+1-l-1)=d-l by omega] at grade
        exact grade
      · rw [highSlices_eq_bot _ _ _ mD (by omega : D<l)]
        exact bot_le
  · intro l beyond
    exact highSlices_eq_bot _ _ _ mD (by omega)
  · exact highSlices_mul_succ_le _ _ _ degree mD early

/-- The two definitions from (5) agree at m. -/
theorem certificateCounts_below (R : Submodule K A) (P X : A) {t m D l : ℕ}
    (degree : D+1=m+t) (inside : l ≤ m) :
    certificateCounts K R P X t m D l =
      finrank K (powerImage (residualImage K R P t) X (m-l)) := by
  rcases lt_or_eq_of_le inside with hl | equal
  · rw [certificateCounts, ite_eq_left hl]
    rfl
  · subst l
    rw [certificateCounts, ite_eq_right (lt_irrefl _), show D+1-m=t by omega,
      Nat.sub_self, powerImage_zero]



section Necessity

variable [Infinite K] [FiniteDimensional K A]

/-- The profile (5) satisfies adjacent growth. The transition from
m−1 to m is handled by the low system; m to m+1 by the high system.
The two share the actual rank of R_t at m. -/
theorem normalized_pencil_growth {d : ℕ} (S : GradedSource K A d)
    (aboveTop : S.piece (d+1) = ⊥) (growth : InverseSystemMacaulay S)
    {i j δ : ℕ} (iBeforeJ : i < j) (firstHalf : 2*j ≤ d) (char : GoodCharacteristic K d)
    (w : NormalizedPencilWitness S i j δ) :
    ∀ l, 0 < l → l < d-i →
      sourceProfile S i j w.P w.X (l+1) ≤ macaulayRaise l (sourceProfile S i j w.P w.X l) := by
  let R := S.piece i
  let t := j-i
  let m := d-j+1
  let D := d-i
  let Rt := residualImage K R w.P t
  have degree : D+1=m+t := by dsimp [D,m,t]; omega
  have mD : m ≤ D := by dsimp [m,D]; omega
  have md : m ≤ d := by dsimp [m]; omega
  have gradRt : Rt ≤ S.piece (d-m) := by
    have grad := S.residual_le_piece w.p_in_one i t
    rw [show i+(t-1)=d-m by dsimp [t,m]; omega] at grad
    exact grad
  have smallScalars : ∀ a, 0 < a → a ≤ m → (a : K) ≠ 0 := by
    intro a ha aM
    exact char.scalar_nonzero a ha (aM.trans md)
  have early : ∀ a, 0 < a → a < t → S.piece 1 * residualImage K R w.P a ≤
      residualImage K R w.P (a+1) := by
    intro a ha ht
    have bounds : a ≤ d-2*i := by dsimp [t] at ht; omega
    exact residualImage_mul_le_next_of_genericRank K (Module.finBasis K A) (Module.finBasis K R)
      (S.piece 1) w.P ha (char.scalar_nonzero a ha (bounds.trans (Nat.sub_le _ _)))
      (w.p_generic a bounds)
  have low := lowSlices_closed S Rt w.x_in_one md gradRt smallScalars
    (fun a ha => w.x_maximal a (by dsimp [m] at ha; omega))
  have high := highSlices_closed S w.p_in_one degree mD (rfl : D=d-i) (by omega : i≤d) early
  have killed := powerImage_top_killed S aboveTop Rt w.x_in_one md gradRt
  have lowAgrees (l : ℕ) (hl : l ≤ m) :
      sliceHilbert (lowSlices Rt w.X m) true l = sourceProfile S i j w.P w.X l := by
    change (∑ a ∈ Finset.range (l+1), finrank K (lowSlices Rt w.X m a)) =
      certificateCounts K R w.P w.X t m D l
    rw [lowSlices_cumulative_finrank Rt w.X m killed hl, certificateCounts_below _ _ _ degree hl]
  have highAgrees (l : ℕ) (lower : m ≤ l) (upper : l ≤ D) :
      sliceHilbert (highSlices R (S.piece 1) w.P t m D) false l = sourceProfile S i j w.P w.X l := by
    change finrank K (highSlices R (S.piece 1) w.P t m D l) =
      certificateCounts K R w.P w.X t m D l
    rw [highSlices_eq_residual _ _ _ lower upper, certificateCounts, ite_eq_right (not_lt_of_ge lower)]
  intro l positive lD
  by_cases left : l < m
  · have h := growth _ low true l positive
    rw [lowAgrees (l+1) (by omega), lowAgrees l (by omega)] at h
    exact h
  · have h := growth _ high false l positive
    rw [highAgrees (l+1) (by omega) (by dsimp [D]; omega),
      highAgrees l (by omega) (by dsimp [D]; omega)] at h
    exact h

/-- The exact positive-drop certificate in §3, with subtraction in
the gain inequality expressed as a sum on the other side. -/
structure NumericalCertificate (i j d n δ : ℕ) where
  x : ℕ → ℕ
  normalized : x 0 = 1
  grows : ∀ l, 0 < l → l < d-i → x (l+1) ≤ macaulayRaise l (x l)
  cost : (∑ l ∈ Finset.Icc 0 (d-i), x l) + (∑ l ∈ Finset.Icc 0 i, x l) ≤ n
  gain : δ + (∑ l ∈ Finset.Icc (i+1) j, x l) ≤ ∑ l ∈ Finset.Icc (d-j+1) (d-i), x l

/-- Starting from a genuine graded source and a strict drop, construct
the original numerical necessity certificate. The separately named
Macaulay input is used only to deduce adjacency on the two actual slice
families, not to supply the profile, its normalization, or its bounds. -/
theorem exists_numerical_certificate_of_drop {d : ℕ} (S : GradedSource K A d)
    (aboveTop : S.piece (d+1) = ⊥) (growth : InverseSystemMacaulay S)
    {i j : ℕ} (iPositive : 0 < i) (iBeforeJ : i < j) (firstHalf : 2*j ≤ d)
    (char : GoodCharacteristic K d) (drop : finrank K (S.piece j) < finrank K (S.piece i)) :
    Nonempty (NumericalCertificate i j d (finrank K (S.piece i))
      (finrank K (S.piece i) - finrank K (S.piece j))) := by
  let δ := finrank K (S.piece i) - finrank K (S.piece j)
  have strictDrop : 0 < δ := by dsimp [δ]; omega
  have dimDrop : finrank K (S.piece j) + δ ≤ finrank K (S.piece i) := by dsimp [δ]; omega
  obtain ⟨w⟩ := exists_normalized_pencil_witness S iPositive iBeforeJ firstHalf strictDrop dimDrop char
  let x := sourceProfile S i j w.P w.X
  refine ⟨⟨x, w.normalized, ?_, w.cost, w.gain⟩⟩
  exact normalized_pencil_growth S aboveTop growth iBeforeJ firstHalf char w

end Necessity

end

end KiwiLean.R401.PencilMacaulayReduction
