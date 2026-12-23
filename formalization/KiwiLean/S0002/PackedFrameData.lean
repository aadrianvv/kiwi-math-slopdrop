import KiwiLean.S0002.DenseLaurentInteger
import KiwiLean.S0002.DenseLaurentBounds
import KiwiLean.S0002.PerturbationClear
import KiwiLean.S0002.StereographicFrame
import KiwiLean.S0002.PerturbationLaurent

/-! Stereographic integer bivariate inputs for the literal 18-term
perturbation. The same operations specialize to exact numerical Laurent
lists and to the genuine complex Fourier polynomials. -/
namespace KiwiLean.S0002.PackedFrameData
open DensePolyCertificate DenseLaurent
open Perturbation PerturbationClear

def Dp : Poly := [[1,0,1],[],[1]]
def Np : Fin 3 → Poly := ![[[],[2]],[[0,2]],[[1,0,-1],[],[-1]]]
def Ep : Fin 3 → Poly := ![[[1,0,1],[],[-1]],[[],[0,-2]],[[],[-2]]]
def Gp : Fin 3 → Poly := ![[[],[0,-2]],[[1,0,-1],[],[1]],[[0,-2]]]

def realL (a : Poly) : Laurent := constL (a,[])
def intL (k : ℤ) : Laurent := constL (intPair k)
def scaleI (k : ℤ) (a : Laurent) : Laurent := scaleL (intPair k) a

def denomL : Laurent := realL (scalePoly 2 Dp)
def coordL (i : Fin 3) : Laurent := ⟨1,[(Ep i,Gp i),zeroPair,(Ep i,scalePoly (-1) (Gp i))]⟩
def normalL (i : Fin 3) : Laurent := realL (scalePoly 2 (Np i))

def Rraw : Laurent := addL (scaleI 3 (addL (addL (powL (coordL 0) 4) (powL (coordL 1) 4)) (powL (coordL 2) 4))) (scaleI (-1) (powL denomL 4))
def Traw : Laurent := scaleI 27 (mulL (mulL (powL (coordL 0) 2) (powL (coordL 1) 2)) (powL (coordL 2) 2))
def Draw : Laurent := scaleI 12 (addL (addL (mulL (powL (coordL 0) 3) (normalL 0))
  (mulL (powL (coordL 1) 3) (normalL 1))) (mulL (powL (coordL 2) 3) (normalL 2)))
def DTraw : Laurent := scaleI 54 (addL (addL
  (mulL (mulL (mulL (coordL 0) (normalL 0)) (powL (coordL 1) 2)) (powL (coordL 2) 2))
  (mulL (mulL (mulL (powL (coordL 0) 2) (coordL 1)) (normalL 1)) (powL (coordL 2) 2)))
  (mulL (mulL (mulL (powL (coordL 0) 2) (powL (coordL 1) 2)) (coordL 2)) (normalL 2)))

def termFactor (i j : ℕ) (a : ℤ) : Laurent := scaleI (a*(2:ℤ)^(6-i)) (powL denomL (24-4*i-6*j))
def fAccum : List Perturbation.Term → Laurent
  | [] => intL 0
  | (i,j,a)::ts => addL (mulL (termFactor i j a) (mulL (powL Rraw i) (powL Traw j))) (fAccum ts)
def aAccum : List Perturbation.Term → Laurent
  | [] => intL 0
  | (i,j,a)::ts => addL (mulL (termFactor i j a) (addL
    (scaleI (i:ℤ) (mulL (mulL (powL Rraw (i-1)) Draw) (powL Traw j)))
    (scaleI (j:ℤ) (mulL (mulL (powL Rraw i) (powL Traw (j-1))) DTraw)))) (aAccum ts)
def Fnum := fAccum Perturbation.terms
def Anum := aAccum Perturbation.terms

noncomputable section
open Complex LaurentPolynomial StereographicFrame

@[simp] lemma eval_Dp (p q : ℝ) : evalPoly p q Dp = D p q := by simp [Dp,D,evalPoly,evalRow];ring
lemma eval_Np (p q : ℝ) (i : Fin 3) : evalPoly p q (Np i)=N p q i := by
  fin_cases i <;> simp [Np,N,evalPoly,evalRow] <;> ring
lemma eval_Ep (p q : ℝ) (i : Fin 3) : evalPoly p q (Ep i)=E p q i := by
  fin_cases i <;> simp [Ep,E,evalPoly,evalRow] <;> ring
lemma eval_Gp (p q : ℝ) (i : Fin 3) : evalPoly p q (Gp i)=G p q i := by
  fin_cases i <;> simp [Gp,G,evalPoly,evalRow] <;> ring

@[simp] lemma eval_realL (p q : ℝ) (a : Poly) : evalL p q (realL a)=C (evalPoly p q a:ℂ) := by
  rw [realL,eval_constL]; congr 1
@[simp] lemma eval_intL (p q : ℝ) (a : ℤ) : evalL p q (intL a)=(a:Λ) := by
  rw [intL,eval_constL,eval_intPair,map_intCast]
@[simp] lemma eval_scaleI (p q : ℝ) (a : ℤ) (d : Laurent) : evalL p q (scaleI a d)=(a:Λ)*evalL p q d := by
  rw [scaleI,eval_scaleL,eval_intPair,map_intCast]
lemma eval_denomL (p q : ℝ) : evalL p q denomL=C ((2*D p q:ℝ):ℂ) := by simp [denomL]
lemma eval_coordL (p q : ℝ) (i : Fin 3) :
  evalL p q (coordL i)=C ((E p q i:ℂ)-(G p q i:ℂ)*I)*T 1+C ((E p q i:ℂ)+(G p q i:ℂ)*I)*T (-1) := by
  have h1 : evalPair p q (Ep i,Gp i)= (E p q i:ℂ)+(G p q i:ℂ)*I := by apply Complex.ext <;> simp [evalPair,eval_Ep,eval_Gp]
  have h2 : evalPair p q (Ep i,scalePoly (-1) (Gp i))=(E p q i:ℂ)-(G p q i:ℂ)*I := by apply Complex.ext <;> simp [evalPair,eval_Ep,eval_Gp]
  simp only [coordL,evalL,evalList,eval_zeroPair,h1,h2,map_zero,mul_zero,add_zero,zero_add,Nat.cast_one]
  have hT : (T (-1):Λ)*T 1*T 1=T 1 := by rw [←T_add]; norm_num
  calc
    _ = C ((E p q i:ℂ)+(G p q i:ℂ)*I)*T (-1)+C ((E p q i:ℂ)-(G p q i:ℂ)*I)*(T (-1)*T 1*T 1) := by ring
    _ = _ := by rw [hT]; ring

lemma eval_normalL (p q : ℝ) (i : Fin 3) : evalL p q (normalL i)=C ((2*N p q i:ℝ):ℂ) := by
  simp [normalL,eval_Np]

lemma eval_Rraw (p q : ℝ) : evalL p q Rraw=rawR (evalL p q denomL) (fun i => evalL p q (coordL i)) := by
  simp [Rraw,rawR];ring
lemma eval_Traw (p q : ℝ) : evalL p q Traw=rawT (fun i => evalL p q (coordL i)) := by simp [Traw,rawT]
lemma eval_Draw (p q : ℝ) : evalL p q Draw=rawDR (fun i => evalL p q (coordL i)) (fun i => evalL p q (normalL i)) := by simp [Draw,rawDR]
lemma eval_DTraw (p q : ℝ) : evalL p q DTraw=rawDT (fun i => evalL p q (coordL i)) (fun i => evalL p q (normalL i)) := by simp [DTraw,rawDT]

lemma eval_fAccum (p q : ℝ) (ts : List Perturbation.Term) :
  evalL p q (fAccum ts)=numerator (evalL p q denomL) (evalL p q Rraw) (evalL p q Traw) ts := by
  induction ts with
  | nil => simp [fAccum,numerator]
  | cons a ts ih => obtain ⟨i,j,a⟩:=a; simp [fAccum,numerator,termFactor,ih];ring
lemma eval_aAccum (p q : ℝ) (ts : List Perturbation.Term) :
  evalL p q (aAccum ts)=dNumerator (evalL p q denomL) (evalL p q Rraw) (evalL p q Traw) (evalL p q Draw) (evalL p q DTraw) ts := by
  induction ts with
  | nil => simp [aAccum,dNumerator]
  | cons a ts ih => obtain ⟨i,j,a⟩:=a; simp [aAccum,dNumerator,termFactor,ih];ring_nf;simp

end
end KiwiLean.S0002.PackedFrameData
