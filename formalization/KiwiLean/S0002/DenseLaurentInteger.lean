import KiwiLean.S0002.DenseLaurent
import KiwiLean.S0002.DensePolyInteger

/-! Simultaneous integer evaluation of every bivariate Laurent coefficient.
The resulting list arithmetic is the small numerical algorithm used to
check the packed identity; it never expands the symbolic coefficient grid. -/
namespace KiwiLean.S0002.DenseLaurentInteger
open DensePolyCertificate DenseLaurent
abbrev NPair := ℤ×ℤ
abbrev NList := List NPair

def zeroN : NPair := (0,0)
def intN (k : ℤ) : NPair := (k,0)
def addN (a b : NPair) : NPair := (a.1+b.1,a.2+b.2)
def mulN (a b : NPair) : NPair := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def addNL : NList → NList → NList
  | [], b => b
  | a, [] => a
  | a::as,b::bs => addN a b::addNL as bs

def scaleNL (a : NPair) : NList→NList := List.map (mulN a)
def mulNL : NList→NList→NList
  | [], _ => []
  | a::as,b => addNL (scaleNL a b) (zeroN::mulNL as b)
def padNL (n : ℕ) (as : NList) : NList := List.replicate n zeroN++as

structure NL where
  rad : ℕ
  cs : NList

def constNL (a : NPair) : NL := ⟨0,[a]⟩
def addNLaurent (a b : NL) : NL :=
  let r := max a.rad b.rad
  ⟨r,addNL (padNL (r-a.rad) a.cs) (padNL (r-b.rad) b.cs)⟩
def mulNLaurent (a b : NL) : NL := ⟨a.rad+b.rad,mulNL a.cs b.cs⟩
def scaleNLaurent (a : NPair) (b : NL) : NL := ⟨b.rad,scaleNL a b.cs⟩
def powNL (a : NL) : ℕ→NL
  | 0 => constNL (intN 1)
  | n+1 => mulNLaurent a (powNL a n)
def atN : NList→ℤ→NPair
  | [],_ => zeroN
  | a::as,n => if n=0 then a else atN as (n-1)
def coeffN (a : NL) (m : ℤ) : NPair := atN a.cs (m+a.rad)

def mapP (x y : ℤ) (a : Pair) : NPair := (DensePolyInteger.eval x y a.1,DensePolyInteger.eval x y a.2)
def mapList (x y : ℤ) (a : Coeffs) : NList := a.map (mapP x y)
def mapL (x y : ℤ) (a : Laurent) : NL := ⟨a.rad,mapList x y a.cs⟩

@[simp] lemma map_zeroP (x y : ℤ) : mapP x y zeroPair=zeroN := rfl
@[simp] lemma map_intP (x y k : ℤ) : mapP x y (intPair k)=intN k := by simp [mapP,intPair,intN,PackedIdentity.eval]
@[simp] lemma map_addP (x y : ℤ) (a b : Pair) : mapP x y (addPair a b)=addN (mapP x y a) (mapP x y b) := by simp [mapP,addPair,addN]
@[simp] lemma map_mulP (x y : ℤ) (a b : Pair) : mapP x y (mulPair a b)=mulN (mapP x y a) (mapP x y b) := by
  simp [mapP,mulPair,mulN,sub_eq_add_neg]
@[simp] lemma map_addList (x y : ℤ) (a b : Coeffs) : mapList x y (addList a b)=addNL (mapList x y a) (mapList x y b) := by
  induction a generalizing b with
  | nil => rfl
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs => simp only [mapList,addList,addNL,List.map_cons,map_addP] at ih ⊢;rw [ih]
@[simp] lemma map_scaleList (x y : ℤ) (a : Pair) (b : Coeffs) : mapList x y (scaleList a b)=scaleNL (mapP x y a) (mapList x y b) := by
  induction b with
  | nil => rfl
  | cons b bs ih => simp only [mapList,scaleList,scaleNL,List.map_cons,map_mulP] at ih ⊢;rw [ih]
@[simp] lemma map_mulList (x y : ℤ) (a b : Coeffs) : mapList x y (mulList a b)=mulNL (mapList x y a) (mapList x y b) := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    rw [mulList,map_addList,map_scaleList]
    change addNL (scaleNL (mapP x y a) (mapList x y b)) (mapP x y zeroPair :: mapList x y (mulList as b)) =
      addNL (scaleNL (mapP x y a) (mapList x y b)) (zeroN :: mulNL (mapList x y as) (mapList x y b))
    rw [map_zeroP,ih]
@[simp] lemma map_pad (x y : ℤ) (n : ℕ) (a : Coeffs) : mapList x y (pad n a)=padNL n (mapList x y a) := by
  simp [mapList,pad,padNL]
@[simp] lemma map_constL (x y : ℤ) (a : Pair) : mapL x y (constL a)=constNL (mapP x y a) := rfl
@[simp] lemma map_addL (x y : ℤ) (a b : Laurent) : mapL x y (addL a b)=addNLaurent (mapL x y a) (mapL x y b) := by simp [mapL,addL,addNLaurent]
@[simp] lemma map_mulL (x y : ℤ) (a b : Laurent) : mapL x y (mulL a b)=mulNLaurent (mapL x y a) (mapL x y b) := by simp [mapL,mulL,mulNLaurent]
@[simp] lemma map_scaleL (x y : ℤ) (a : Pair) (b : Laurent) : mapL x y (scaleL a b)=scaleNLaurent (mapP x y a) (mapL x y b) := by simp [mapL,scaleL,scaleNLaurent]
@[simp] lemma map_powL (x y : ℤ) (a : Laurent) (n : ℕ) : mapL x y (powL a n)=powNL (mapL x y a) n := by
  induction n with
  | zero => simp [powL,powNL]
  | succ n ih => simp [powL,powNL,ih]

@[simp] lemma map_at (x y : ℤ) (a : Coeffs) (m : ℤ) : mapP x y (atExponent a m)=atN (mapList x y a) m := by
  induction a generalizing m with
  | nil => rfl
  | cons a as ih => by_cases h : m=0 <;> simp [atExponent,atN,mapList,h,ih]
@[simp] lemma map_coeffL (x y : ℤ) (a : Laurent) (m : ℤ) : mapP x y (coeffL a m)=coeffN (mapL x y a) m := by simp [coeffL,coeffN,mapL]

end KiwiLean.S0002.DenseLaurentInteger
