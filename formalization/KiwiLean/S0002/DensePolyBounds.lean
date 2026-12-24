import KiwiLean.S0002.DensePolyCertificate

/-! Computable coefficient ℓ¹ and width upper bounds for the integer list
polynomial evaluator. These are sufficient for rigorous packed coefficient
reconstruction without evaluating the symbolic convolution. -/
namespace KiwiLean.S0002.DensePolyBounds
open DensePolyCertificate

def rowMass : Row → ℕ
  | [] => 0
  | a::as => a.natAbs+rowMass as

def mass : Poly → ℕ
  | [] => 0
  | r::rs => rowMass r+mass rs

def width : Poly → ℕ
  | [] => 0
  | r::rs => max r.length (width rs)

lemma rowMass_add (a b : Row) : rowMass (addRow a b)≤rowMass a+rowMass b := by
  induction a generalizing b with
  | nil => simp [addRow,rowMass]
  | cons a as ih =>
    cases b with
    | nil => simp [addRow,rowMass]
    | cons b bs =>
      simp only [addRow,rowMass]
      have H := Nat.add_le_add (Int.natAbs_add_le a b) (ih bs)
      omega

lemma rowMass_scale (k : ℤ) (a : Row) : rowMass (scaleRow k a)=k.natAbs*rowMass a := by
  induction a with
  | nil => simp [scaleRow,rowMass]
  | cons a as ih => simp only [scaleRow,List.map_cons,rowMass,Int.natAbs_mul] at ih ⊢;rw [ih,Nat.mul_add]

lemma rowMass_mul (a b : Row) : rowMass (mulRow a b)≤rowMass a*rowMass b := by
  induction a with
  | nil => simp [mulRow,rowMass]
  | cons a as ih =>
    calc
      _ ≤ rowMass (scaleRow a b)+rowMass (0::mulRow as b) := rowMass_add _ _
      _ ≤ a.natAbs*rowMass b+rowMass as*rowMass b := by
        simp only [rowMass_scale,rowMass,Int.natAbs_zero,zero_add]; exact Nat.add_le_add_left ih _
      _ = _ := by rw [rowMass,Nat.add_mul]

lemma mass_add (a b : Poly) : mass (addPoly a b)≤mass a+mass b := by
  induction a generalizing b with
  | nil => simp [addPoly,mass]
  | cons a as ih =>
    cases b with
    | nil => simp [addPoly,mass]
    | cons b bs =>
      simp only [addPoly,mass]
      have H := Nat.add_le_add (rowMass_add a b) (ih bs)
      omega

lemma mass_scale (k : ℤ) (a : Poly) : mass (scalePoly k a)=k.natAbs*mass a := by
  induction a with
  | nil => simp [scalePoly,mass]
  | cons a as ih => simp only [scalePoly,List.map_cons,mass,rowMass_scale] at ih ⊢;rw [ih,Nat.mul_add]

lemma mass_rowTimes (r : Row) (a : Poly) : mass (rowTimesPoly r a)≤rowMass r*mass a := by
  induction a with
  | nil => simp [rowTimesPoly,mass]
  | cons a as ih =>
    simp only [rowTimesPoly,List.map_cons,mass] at ih ⊢
    rw [Nat.mul_add]
    exact Nat.add_le_add (rowMass_mul r a) ih

lemma mass_mul (a b : Poly) : mass (mulPoly a b)≤mass a*mass b := by
  induction a with
  | nil => simp [mulPoly,mass]
  | cons a as ih =>
    calc
      _ ≤ mass (rowTimesPoly a b)+mass ([]::mulPoly as b) := mass_add _ _
      _ ≤ rowMass a*mass b+mass as*mass b := by
        simp only [mass,rowMass,zero_add]; exact Nat.add_le_add (mass_rowTimes a b) ih
      _ = _ := by rw [mass,Nat.add_mul]

lemma mass_pow (a : Poly) (n : ℕ) : mass (powPoly a n)≤(mass a)^n := by
  induction n with
  | zero => simp [powPoly,mass,rowMass]
  | succ n ih =>
    simpa only [powPoly,pow_succ'] using (mass_mul a (powPoly a n)).trans (Nat.mul_le_mul_left _ ih)

lemma row_length_add (a b : Row) : (addRow a b).length≤max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addRow]
  | cons a as ih =>
    cases b with
    | nil => simp [addRow]
    | cons b bs => simp only [addRow,List.length_cons]; have H := ih bs; omega

lemma row_length_scale (k : ℤ) (a : Row) : (scaleRow k a).length=a.length := by simp [scaleRow]

lemma row_length_mul (a b : Row) : (mulRow a b).length≤a.length+b.length := by
  induction a with
  | nil => simp [mulRow]
  | cons a as ih =>
    simp only [mulRow,List.length_cons]
    have H := row_length_add (scaleRow a b) (0::mulRow as b)
    simp only [row_length_scale,List.length_cons] at H
    omega

lemma width_add (a b : Poly) : width (addPoly a b)≤max (width a) (width b) := by
  induction a generalizing b with
  | nil => simp [addPoly,width]
  | cons a as ih =>
    cases b with
    | nil => simp [addPoly,width]
    | cons b bs =>
      simp only [addPoly,width]
      have H := row_length_add a b
      have H' := ih bs
      omega

lemma width_scale (k : ℤ) (a : Poly) : width (scalePoly k a)=width a := by
  induction a with
  | nil => simp [scalePoly,width]
  | cons a as ih => simp only [scalePoly,List.map_cons,width,row_length_scale] at ih ⊢;rw [ih]

lemma width_rowTimes (r : Row) (a : Poly) : width (rowTimesPoly r a)≤r.length+width a := by
  induction a with
  | nil => simp [rowTimesPoly,width]
  | cons a as ih =>
    simp only [rowTimesPoly,List.map_cons,width] at ih ⊢
    have H := row_length_mul r a
    omega

lemma width_mul (a b : Poly) : width (mulPoly a b)≤width a+width b := by
  induction a with
  | nil => simp [mulPoly,width]
  | cons a as ih =>
    have H := width_add (rowTimesPoly a b) ([]::mulPoly as b)
    have H' := width_rowTimes a b
    simp only [mulPoly,width,List.length_nil,zero_max] at H ⊢
    omega

lemma width_pow (a : Poly) (n : ℕ) : width (powPoly a n)≤1+n*width a := by
  induction n with
  | zero => simp [powPoly,width]
  | succ n ih =>
    simp only [powPoly]
    have H := width_mul a (powPoly a n)
    rw [Nat.succ_mul]
    omega

lemma row_digit_mass (r : Row) : ∀ z ∈ r, z.natAbs≤rowMass r := by
  induction r with
  | nil => simp
  | cons a as ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · simp [rowMass]
    · exact (ih _ hz).trans (Nat.le_add_left _ _)

lemma row_mass_bound (p : Poly) : ∀ r∈p,rowMass r≤mass p := by
  induction p with
  | nil => simp
  | cons a as ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [mass]
    · exact (ih _ hr).trans (Nat.le_add_left _ _)

lemma digit_bound (p : Poly) (r : Row) (hr : r∈p) (z : ℤ) (hz : z∈r) : z.natAbs ≤ mass p :=
  (row_digit_mass r z hz).trans (row_mass_bound p r hr)

lemma row_width_bound (p : Poly) (r : Row) (hr : r∈p) : r.length ≤ width p := by
  induction p with
  | nil => simp at hr
  | cons a as ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

end KiwiLean.S0002.DensePolyBounds
