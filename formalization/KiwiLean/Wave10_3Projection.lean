import KiwiLean.Wave10_3SquareZero
import KiwiLean.Wave10_3Mixing

/-! Wave 10.3: projecting out a variable preserves the permitted row laws. -/
namespace KiwiLean.Wave10_3Projection
open Finset KiwiLean.Wave10_3SquareZero

section Laws
variable {F : Type*} [Fintype F] [AddCommGroup F]

def differenceLaw (u v : F → ℝ) (z : F) : ℝ := ∑ y, u (z+y)*v y

theorem differenceLaw_sum (u v : F → ℝ) (hu : ∑ y, u y = 1) (hv : ∑ y, v y = 1) :
    ∑ z, differenceLaw u v z = 1 := by
  unfold differenceLaw
  rw [sum_comm]
  calc
    _ = ∑ y, (∑ z, u (z+y))*v y := by simp only [sum_mul]
    _ = ∑ y, 1 * v y := by
      apply sum_congr rfl
      intro y _
      rw [show (∑ z, u (z+y)) = ∑ z, u z from Equiv.sum_comp (Equiv.addRight y) u,hu]
    _ = 1 := by simpa using hv

theorem differenceLaw_capped (u v : F → ℝ) (η : ℝ)
    (hu : ∀ y, 0 ≤ u y) (hv : ∀ y, 0 ≤ v y) (hv1 : ∑ y, v y = 1)
    (hc : ∀ y, u y ≤ η) (z : F) :
    0 ≤ differenceLaw u v z ∧ differenceLaw u v z ≤ η := by
  constructor
  · exact sum_nonneg (fun _ _ => mul_nonneg (hu _) (hv _))
  · calc
      _ ≤ ∑ y, η*v y := sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (hc _) (hv y))
      _ = η := by rw [← mul_sum,hv1,mul_one]

/-- Difference law is the actual pushforward of the independent pair. -/
theorem push_difference [DecidableEq F] (u v : F → ℝ) (z : F) :
    Wave10_3Mixing.pushMass (fun x : F×F => u x.1*v x.2) (fun x => x.1-x.2) z =
      differenceLaw u v z := by
  classical
  unfold Wave10_3Mixing.pushMass differenceLaw
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro y _
  have E (x : F) : (if x-y=z then u x*v y else 0) = if x=z+y then u x*v y else 0 := by
    by_cases h : x=z+y
    · simp [h]
    · have h' : x-y ≠ z := fun H => h (sub_eq_iff_eq_add.mp H)
      simp [h,h']
  simp_rw [E]
  simp

/-- For any downstream statistic, replacing the pair by its difference
with the projected law preserves its exact finite expectation. -/
theorem difference_expectation (u v f : F → ℝ) :
    (∑ x, ∑ y, u x * v y * f (x-y)) = ∑ z, differenceLaw u v z * f z := by
  rw [sum_comm]
  calc
    _ = ∑ y, ∑ z, u (z+y)*v y*f z := by
      apply sum_congr rfl
      intro y _
      simpa using (Equiv.sum_comp (Equiv.addRight y) (fun x => u x*v y*f (x-y))).symm
    _ = _ := by
      rw [sum_comm]
      unfold differenceLaw
      simp only [sum_mul]

#print axioms difference_expectation
#print axioms differenceLaw_capped
#print axioms push_difference
end Laws

section Coefficients
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

abbrev Without (j : V) := {i : V // i ≠ j}

def includeVar (j : V) : Without j ↪ V := ⟨Subtype.val, Subtype.val_injective⟩

def restrictCoeff (j : V) (g : Coeff V R) : Coeff (Without j) R :=
  fun S => g (S.map (includeVar j))

def projectCoeff (i j : V) (g : Coeff V R) : Coeff (Without j) R :=
  restrictCoeff j (identify g i j)

def projectRow (i j : V) (a : V → R) : Without j → R :=
  fun k => if k.val = i then a i - a j else a k.val

/-- An embedded square-free coefficient can be multiplied on the smaller
ambient type by deleting the term at the omitted index. -/
theorem restrict_mulForm (g : Coeff V R) (j : V) (a : V → R) :
    restrictCoeff j (mulForm g a) =
      mulForm (restrictCoeff j g) (fun k : Without j => a k.val) := by
  classical
  funext S
  let e := includeVar j
  have E (k : Without j) : mulVar g k.val (S.map e) = mulVar (restrictCoeff j g) k S := by
    unfold mulVar restrictCoeff
    have H : k.val ∈ S.map e ↔ k ∈ S := mem_map' e
    have HE : (S.map e).erase k.val = (S.erase k).map e := by
      exact (map_erase e S k).symm
    change (if k.val ∈ S.map e then g ((S.map e).erase k.val) else 0) =
      if k ∈ S then g ((S.erase k).map e) else 0
    by_cases h : k ∈ S
    · simp only [ite_eq_left h,ite_eq_left (H.mpr h),HE]
    · simp only [ite_eq_right h,ite_eq_right (mt H.mp h)]
  have HJ : j ∉ S.map e := by
    intro H
    obtain ⟨k,_,hk⟩ := mem_map.mp H
    exact k.property hk
  unfold restrictCoeff mulForm
  simp only [Finset.sum_apply,Pi.smul_apply]
  rw [← sum_erase_add _ _ (mem_univ j)]
  have Hz : mulVar g j (S.map (includeVar j)) = 0 := by
    exact ite_eq_right HJ
  rw [Hz,smul_zero,add_zero]
  have Hs : ∀ k : V, k ∈ (univ : Finset V).erase j ↔ k ≠ j := by simp
  rw [sum_subtype _ Hs]
  apply sum_congr rfl
  intro k _
  exact congrArg (a k.val • ·) (E k)

theorem project_mulForm (g : Coeff V R) {i j : V} (hij : i ≠ j) (a : V → R) :
    projectCoeff i j (mulForm g a) =
      mulForm (projectCoeff i j g) (projectRow i j a) := by
  unfold projectCoeff
  rw [identify_mulForm g a hij,restrict_mulForm]
  congr 1
  funext k
  simp [projectRow,k.property]

omit [Fintype V] in
theorem project_eq_zero_iff (g : Coeff V R) (i j : V) :
    projectCoeff i j g = 0 ↔ identify g i j = 0 := by
  classical
  constructor
  · intro h
    funext S
    by_cases hj : j ∈ S
    · simp [identify,hj]
    · let f : S ↪ Without j :=
        ⟨fun a => ⟨a.val,fun h => hj (h ▸ a.property)⟩,
          fun a b hab => Subtype.ext (congrArg (fun x : Without j => x.val) hab)⟩
      let S' := S.attach.map f
      have eq : S'.map (includeVar j) = S := by
        ext a
        simp only [S',mem_map,mem_attach,true_and]
        constructor
        · rintro ⟨b,⟨c,hc⟩,hab⟩
          have cb : c.val = b.val := congrArg Subtype.val hc
          have ba : b.val = a := hab
          exact (cb.trans ba) ▸ c.property
        · intro ha
          let c : S := ⟨a,ha⟩
          exact ⟨f c,⟨c,rfl⟩,rfl⟩
      have h' := congrFun h S'
      change identify g i j (S'.map (includeVar j)) = 0 at h'
      change identify g i j S = 0
      simpa only [eq] using h'
  · intro h
    funext S
    exact congrFun h (S.map (includeVar j))

omit [Fintype V] in
theorem collision_iff_project_eq_zero (g : Coeff V R) {i j : V} (hne : i ≠ j) :
    mulVar g i = mulVar g j ↔ projectCoeff i j g = 0 :=
  (equal_mulVars_iff_identify_zero g hne).trans (project_eq_zero_iff g i j).symm

def constantOne : Coeff V R := fun S => if S = ∅ then 1 else 0

def rowProduct : List (V → R) → Coeff V R
  | [] => constantOne
  | a :: as => mulForm (rowProduct as) a

omit [Fintype V] in
theorem project_constantOne (i j : V) :
    projectCoeff i j (constantOne : Coeff V R) = constantOne := by
  classical
  funext S
  unfold projectCoeff restrictCoeff identify constantOne
  have H (t : Without j) : (includeVar j) t ≠ j := t.property
  have hn : j ∉ S.map (includeVar j) := by
    intro h
    obtain ⟨t,_,ht⟩ := mem_map.mp h
    exact H t ht
  simp only [hn,ite_false,map_eq_empty,insert_ne_empty]
  split <;> simp

/-- An entire product of projected rows equals the actual projection of
the original coefficient product, into a space with one fewer variable. -/
theorem project_rowProduct {i j : V} (hij : i ≠ j) (rows : List (V → R)) :
    projectCoeff i j (rowProduct rows) = rowProduct (rows.map (projectRow i j)) := by
  induction rows with
  | nil => exact project_constantOne _ _
  | cons a t ih => simp only [rowProduct,List.map_cons,project_mulForm _ hij,ih]

#print axioms collision_iff_project_eq_zero
#print axioms project_rowProduct
#print axioms project_mulForm
end Coefficients
section Sample
variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F]

def insertSample (j : V) (x : F) (rest : Without j → F) (i : V) : F :=
  if h : i = j then x else rest ⟨i,h⟩

omit [Fintype V] [Fintype F] in
@[simp] theorem insertSample_self (j : V) (x : F) (rest : Without j → F) :
    insertSample j x rest j = x := by simp [insertSample]

omit [Fintype V] [Fintype F] in
@[simp] theorem insertSample_other (j : V) (x : F) (rest : Without j → F) (i : Without j) :
    insertSample j x rest i.val = rest i := by simp [insertSample,i.property]

def splitSampleEquiv (j : V) : (F × (Without j → F)) ≃ (V → F) where
  toFun t := insertSample j t.1 t.2
  invFun x := (x j,fun i => x i.val)
  left_inv t := by
    apply Prod.ext
    · exact insertSample_self _ _ _
    · funext i; exact insertSample_other _ _ _ i
  right_inv x := by
    funext i
    by_cases h : i=j <;> simp [insertSample,h]

theorem sample_expectation_split (j : V) (w : V → F → ℝ) (φ : (V → F) → ℝ) :
    (∑ t, (∏ i, w i (t i)) * φ t) =
      ∑ x : F, ∑ r : Without j → F,
        (w j x * ∏ i : Without j, w i.val (r i)) * φ (insertSample j x r) := by
  classical
  rw [← Equiv.sum_comp (splitSampleEquiv j),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro r _
  change (∏ i, w i (insertSample j x r i)) * φ (insertSample j x r) = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [insertSample_self,insertSample_other]

#print axioms sample_expectation_split
end Sample
section RowLaw
variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [CommRing F]

def projectedLaw (i j : V) (w : V → F → ℝ) (k : Without j) : F → ℝ :=
  if k.val = i then differenceLaw (w i) (w j) else w k.val

omit [Fintype V] in
theorem projectedLaw_properties (i j : V) (w : V → F → ℝ) (η : ℝ)
    (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1) (wa : ∀ i x, w i x ≤ η) :
    (∀ k x, 0 ≤ projectedLaw i j w k x ∧ projectedLaw i j w k x ≤ η) ∧
    (∀ k, ∑ x, projectedLaw i j w k x = 1) := by
  constructor
  · intro k x
    unfold projectedLaw
    split
    · exact differenceLaw_capped _ _ η (wn i) (wn j) (wp j) (wa i) x
    · exact ⟨wn k.val x, wa k.val x⟩
  · intro k
    unfold projectedLaw
    by_cases h : k.val = i
    · simpa only [ite_eq_left h] using differenceLaw_sum (w i) (w j) (wp i) (wp j)
    · simpa only [ite_eq_right h] using wp k.val

/-- Two original coordinates are replaced by their difference, independent
of the remaining coordinates, as an equality for every statistic. -/
theorem projected_row_expectation {i j : V} (hne : i ≠ j) (w : V → F → ℝ)
    (φ : (Without j → F) → ℝ) :
    (∑ x : V → F, (∏ k, w k (x k)) * φ (projectRow i j x)) =
      ∑ y : Without j → F, (∏ k, projectedLaw i j w k (y k)) * φ y := by
  classical
  let i' : Without j := ⟨i,hne⟩
  let A := Without i'
  let rMass (r : A → F) : ℝ := ∏ k, w k.val.val (r k)
  have joined (x y : F) (r : A → F) :
      projectRow i j (insertSample j x (insertSample i' y r)) =
      insertSample i' (y-x) r := by
    funext k
    by_cases hk : k=i'
    · subst k
      simp [projectRow,insertSample,i',hne]
    · have hval : k.val ≠ i := fun H => hk (Subtype.ext H)
      simp [projectRow,hval,insertSample,i',k.property,hk]
  have hw (y : F) (r : A → F) :
      ∏ k : Without j, w k.val (insertSample i' y r k) = w i y * rMass r := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i']
    simp only [insertSample_self,insertSample_other]
    rfl
  have hw' (z : F) (r : A → F) :
      ∏ k : Without j, projectedLaw i j w k (insertSample i' z r k) =
        differenceLaw (w i) (w j) z * rMass r := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i']
    simp only [insertSample_self,insertSample_other,projectedLaw,show i'.val = i from rfl,
      ite_true]
    congr 1
    apply prod_congr rfl
    intro k _
    have hval : k.val.val ≠ i := fun H => k.property (Subtype.ext H)
    rw [ite_eq_right hval]
  rw [sample_expectation_split j w (fun x => φ (projectRow i j x))]
  have left (x : F) :
      (∑ r : Without j → F,
        (w j x * ∏ k : Without j, w k.val (r k)) * φ (projectRow i j (insertSample j x r))) =
      ∑ y : F, ∑ r : A → F, w j x * ((w i y * rMass r) * φ (insertSample i' (y-x) r)) := by
    simp only [mul_assoc, ← mul_sum]
    congr 1
    rw [sample_expectation_split i' (fun k : Without j => w k.val)
      (fun r => φ (projectRow i j (insertSample j x r)))]
    simp only [joined,rMass,mul_assoc,mul_sum,show i'.val = i from rfl]
    rfl
  simp_rw [left]
  calc
    _ = ∑ x : F, ∑ r : A → F, ∑ y : F,
        w j x * (w i y * rMass r * φ (insertSample i' (y-x) r)) :=
      sum_congr rfl (fun x _ => sum_comm)
    _ = ∑ r : A → F, ∑ x : F, ∑ y : F,
        w j x * (w i y * rMass r * φ (insertSample i' (y-x) r)) := sum_comm
    _ = ∑ r : A → F, ∑ y : F, ∑ x : F,
        w j x * (w i y * rMass r * φ (insertSample i' (y-x) r)) :=
      sum_congr rfl (fun r _ => sum_comm)
    _ = ∑ r : A → F, (∑ y : F, ∑ x : F, w i y * w j x * φ (insertSample i' (y-x) r)) * rMass r := by
      apply sum_congr rfl
      intro r _
      simp only [sum_mul]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      ring
    _ = ∑ r : A → F, (∑ z, differenceLaw (w i) (w j) z * φ (insertSample i' z r)) * rMass r := by
      apply sum_congr rfl
      intro r _
      exact congrArg (· * rMass r) (difference_expectation (w i) (w j) (fun z => φ (insertSample i' z r)))
    _ = _ := by
      rw [sample_expectation_split i' (projectedLaw i j w) φ]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_mul]
      apply sum_congr rfl
      intro z _
      have h' := hw' z r
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i'] at h'
      simp only [insertSample_self,insertSample_other] at h'
      rw [h']
      ring

/-- Expectation of a statistic of the coefficient product for independent
rows with possibly unrelated atom laws. -/
noncomputable def coefficientExpectation
    (laws : List (V → F → ℝ)) (φ : Coeff V F → ℝ) : ℝ :=
  match laws with
  | [] => φ constantOne
  | w :: rest => ∑ x : V → F, (∏ i, w i (x i)) *
      coefficientExpectation rest (fun g => φ (mulForm g x))

/-- The expected projected product has exactly the law of the smaller
independent matrix, even for entry-dependent atom laws. -/
theorem project_coefficientExpectation {i j : V} (hne : i ≠ j)
    (laws : List (V → F → ℝ)) (φ : Coeff (Without j) F → ℝ) :
    coefficientExpectation laws (fun g => φ (projectCoeff i j g)) =
      coefficientExpectation (laws.map (projectedLaw i j)) φ := by
  induction laws generalizing φ with
  | nil => simp only [coefficientExpectation,List.map_nil,project_constantOne]
  | cons w rest ih =>
    simp only [coefficientExpectation,List.map_cons,project_mulForm _ hne]
    have H (x : V → F) :
        coefficientExpectation rest (fun g => φ (mulForm (projectCoeff i j g) (projectRow i j x))) =
          coefficientExpectation (rest.map (projectedLaw i j))
            (fun g => φ (mulForm g (projectRow i j x))) :=
      ih (fun g => φ (mulForm g (projectRow i j x)))
    simp only [H]
    exact projected_row_expectation hne w
      (fun a => coefficientExpectation (rest.map (projectedLaw i j)) (fun g => φ (mulForm g a)))

#print axioms project_coefficientExpectation
#print axioms projectedLaw_properties
#print axioms projected_row_expectation
end RowLaw
end KiwiLean.Wave10_3Projection
