import KiwiLean.S0002.PackedQPolynomial

/-! A bounded-expression interpreter eliminates every large symbolic
coefficient expansion from the packed digit/width estimates. -/
namespace KiwiLean.S0002.PackedQBounds
open DenseLaurent DenseLaurentBounds DensePolyCertificate DensePolyBounds PackedFrameData PackedQPolynomial

inductive LE where
  | base : Laurent→LE
  | add : LE→LE→LE
  | mul : LE→LE→LE
  | scale : Pair→LE→LE
  | pow : LE→ℕ→LE

def LE.run : LE→Laurent
  | .base a => a
  | .add a b => addL a.run b.run
  | .mul a b => mulL a.run b.run
  | .scale k a => scaleL k a.run
  | .pow a n => powL a.run n
def LE.mass : LE→ℕ
  | .base a => massL a
  | .add a b => a.mass+b.mass
  | .mul a b => a.mass*b.mass
  | .scale k a => massP k*a.mass
  | .pow a n => a.mass^n
def LE.width : LE→ℕ
  | .base a => widthL a
  | .add a b => max a.width b.width
  | .mul a b => a.width+b.width
  | .scale k a => widthP k+a.width
  | .pow a n => 1+n*a.width

theorem LE.mass_le (a : LE) : massL a.run≤a.mass := by
  induction a with
  | base => exact le_rfl
  | add a b ha hb => exact (mass_addL _ _).trans (Nat.add_le_add ha hb)
  | mul a b ha hb => exact (mass_mulL _ _).trans (Nat.mul_le_mul ha hb)
  | scale k a ha => exact (mass_scaleL _ _).trans (Nat.mul_le_mul_left _ ha)
  | pow a n ha => exact (mass_powL _ _).trans (Nat.pow_le_pow_left ha n)
theorem LE.width_le (a : LE) : widthL a.run≤a.width := by
  induction a with
  | base => exact le_rfl
  | add a b ha hb => exact (width_addL _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (width_mulL _ _).trans (Nat.add_le_add ha hb)
  | scale k a ha => exact (width_scaleL _ _).trans (Nat.add_le_add_left ha _)
  | pow a n ha => exact (width_powL _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left n ha) _)

abbrev ci (i : Fin 3) : LE := .base (coordL i)
abbrev ni (i : Fin 3) : LE := .base (normalL i)
abbrev dl : LE := .base denomL
def scaleE (k : ℤ) (a : LE) : LE := .scale (intPair k) a

def re : LE := .add (scaleE 3 (.add (.add (.pow (ci 0) 4) (.pow (ci 1) 4)) (.pow (ci 2) 4))) (scaleE (-1) (.pow dl 4))
def te : LE := scaleE 27 (.mul (.mul (.pow (ci 0) 2) (.pow (ci 1) 2)) (.pow (ci 2) 2))
def dre : LE := scaleE 12 (.add (.add (.mul (.pow (ci 0) 3) (ni 0)) (.mul (.pow (ci 1) 3) (ni 1))) (.mul (.pow (ci 2) 3) (ni 2)))
def dte : LE := scaleE 54 (.add (.add
  (.mul (.mul (.mul (ci 0) (ni 0)) (.pow (ci 1) 2)) (.pow (ci 2) 2))
  (.mul (.mul (.mul (.pow (ci 0) 2) (ci 1)) (ni 1)) (.pow (ci 2) 2)))
  (.mul (.mul (.mul (.pow (ci 0) 2) (.pow (ci 1) 2)) (ci 2)) (ni 2)))
def feFactor (i j : ℕ) (a : ℤ) : LE := scaleE (a*(2:ℤ)^(6-i)) (.pow dl (24-4*i-6*j))
def fe : List Perturbation.Term→LE
  | [] => .base (intL 0)
  | (i,j,a)::ts => .add (.mul (feFactor i j a) (.mul (.pow re i) (.pow te j))) (fe ts)
def ae : List Perturbation.Term→LE
  | [] => .base (intL 0)
  | (i,j,a)::ts => .add (.mul (feFactor i j a) (.add
    (scaleE (i:ℤ) (.mul (.mul (.pow re (i-1)) dre) (.pow te j)))
    (scaleE (j:ℤ) (.mul (.mul (.pow re i) (.pow te (j-1))) dte)))) (ae ts)

lemma fe_run (ts : List Perturbation.Term) : (fe ts).run=fAccum ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih => obtain ⟨i,j,a⟩:=p;simp only [fe,fAccum,LE.run,ih];rfl
lemma ae_run (ts : List Perturbation.Term) : (ae ts).run=aAccum ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih => obtain ⟨i,j,a⟩:=p;simp only [ae,aAccum,LE.run,ih];rfl

inductive PE where
  | base : Poly→PE
  | coeff : LE→ℤ→Bool→PE
  | add : PE→PE→PE
  | mul : PE→PE→PE
  | scale : ℤ→PE→PE
  | pow : PE→ℕ→PE

def PE.run : PE→Poly
  | .base a => a
  | .coeff a m im => if im then (coeffL a.run m).2 else (coeffL a.run m).1
  | .add a b => addPoly a.run b.run
  | .mul a b => mulPoly a.run b.run
  | .scale k a => scalePoly k a.run
  | .pow a n => powPoly a.run n
def PE.mass : PE→ℕ
  | .base a => DensePolyBounds.mass a
  | .coeff a _ _ => a.mass
  | .add a b => a.mass+b.mass
  | .mul a b => a.mass*b.mass
  | .scale k a => k.natAbs*a.mass
  | .pow a n => a.mass^n
def PE.width : PE→ℕ
  | .base a => DensePolyBounds.width a
  | .coeff a _ _ => a.width
  | .add a b => max a.width b.width
  | .mul a b => a.width+b.width
  | .scale _ a => a.width
  | .pow a n => 1+n*a.width

theorem PE.mass_le (a : PE) : DensePolyBounds.mass a.run≤a.mass := by
  induction a with
  | base => exact le_rfl
  | coeff a m im =>
    have H := (mass_coeff a.run m).trans a.mass_le
    have H' : DensePolyBounds.mass ((coeffL a.run m).1)+DensePolyBounds.mass ((coeffL a.run m).2)≤a.mass := H
    cases im <;> simp only [PE.run,PE.mass,Bool.false_eq_true,ite_false,ite_true] <;> omega
  | add a b ha hb => exact (mass_add _ _).trans (Nat.add_le_add ha hb)
  | mul a b ha hb => exact (mass_mul _ _).trans (Nat.mul_le_mul ha hb)
  | scale k a ha => simp only [PE.mass,PE.run,mass_scale];exact Nat.mul_le_mul_left _ ha
  | pow a n ha => exact (mass_pow _ _).trans (Nat.pow_le_pow_left ha n)
theorem PE.width_le (a : PE) : DensePolyBounds.width a.run≤a.width := by
  induction a with
  | base => exact le_rfl
  | coeff a m im =>
    have H := (width_coeff a.run m).trans a.width_le
    have H' : max (DensePolyBounds.width ((coeffL a.run m).1)) (DensePolyBounds.width ((coeffL a.run m).2))≤a.width := H
    cases im <;> simp only [PE.run,PE.width,Bool.false_eq_true,ite_false,ite_true] <;> omega
  | add a b ha hb => exact (width_add _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (width_mul _ _).trans (Nat.add_le_add ha hb)
  | scale k a ha => simp only [PE.width,PE.run,width_scale];exact ha
  | pow a n ha => exact (width_pow _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left n ha) _)

def selE (m : ℕ) : LE := if m%2=0 then fe Perturbation.terms else ae Perturbation.terms
def qE (m : ℕ) : PE := .scale (4*Laurent.weight m) (.add (.pow (.coeff (selE m) m false) 2) (.pow (.coeff (selE m) m true) 2))
def qAccE : List ℕ→PE
  | []=>.base []
  | m::ms=>.add (qE m) (qAccE ms)
lemma qAcc_run (ms : List ℕ) : (qAccE ms).run=Qacc ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [qAccE,Qacc,PE.run,ih,qE,qTerm,selected,selE,Fnum,Anum]
    by_cases h : m%2=0 <;> simp [h,fe_run,ae_run]

def dpe : PE := .base Dp
def npe (i : Fin 3) : PE := .base (Np i)
def rne : PE := .add (.scale 3 (.add (.add (.pow (npe 0) 4) (.pow (npe 1) 4)) (.pow (npe 2) 4))) (.scale (-1) (.pow dpe 4))
def tne : PE := .scale 27 (.mul (.mul (.pow (npe 0) 2) (.pow (npe 1) 2)) (.pow (npe 2) 2))
def cAccE : List HomogeneousBridge.Term→PE
  | []=>.base []
  | (i,j,a)::ts => .add (.scale (a*(24:ℤ)^(2*i+3*j)) (.mul (.mul (.pow rne i) (.pow tne j)) (.pow dpe (48-4*i-6*j)))) (cAccE ts)
lemma cAcc_run (ts : List HomogeneousBridge.Term) : (cAccE ts).run=candidateAcc ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih => obtain ⟨i,j,a⟩:=p;simp only [cAccE,candidateAcc,PE.run,ih];rfl

def differenceE : PE := .add (.scale HomogeneousInput.denominator (qAccE modes)) (.scale (-(Laurent.W*MC^2)) (cAccE HomogeneousInput.terms))
lemma difference_run : differenceE.run=difference := by simp [differenceE,difference,PE.run,qAcc_run,cAcc_run,Qnum,Cnum]

end KiwiLean.S0002.PackedQBounds
