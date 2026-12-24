import KiwiLean.R412.SearchTapeFormula
import KiwiLean.R412.SearchTerminalLimits

/-! Fixed arithmetic circuits for real Bins constants. The eight
input words are counted dimensions, normalized static parameters and
the true floor-log depth. All expression shapes are fixed regardless
of instance size; generic CellExpr.run_spec is the bit-width/work
certificate. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation.Exact
namespace LimitCircuit
abbrev Expr := CellExpr (Fin 8)
def pw (p : Expr) : ℕ→Expr
  | 0=>1
  | k+1=>pw p k*p
def hi (p q : Expr) : Expr := CellExpr.op .max p q

def scale (M b : Expr) : Expr := pw (100000000*M) 12*(24000000000000*pw M 3*pw b 3)
def bump (M b : Expr) : Expr :=
  let α:=1/(100*M)
  let θ:=(α/(100000*b))/(1000*pw b 2*M)
  hi (pw M 5*600*pw (100000000*M) 12/θ) (pw M 2*4*scale M b)
def densityExpr (M N edges b Δ : Expr) : Expr :=
  let ε:=(1/(100*M)/(100000*b))/(10*b)
  let c:=1000000*Δ
  let p:=edges*2*(18000000*c*b/ε)
  let w:=(N+1)*(edges*2)*(200/ε)
  w+(2*c*b+200*Δ)*hi (20*scale M b) ((N+1)*(p+bump M b))
def separation (M b Δ : Expr) : Expr :=100*pw b 2*(1+10*(1000000*Δ)*M)
def sizeM : Expr := .arg 0
def sizeN : Expr := .arg 1
def sizeE : Expr := .arg 2
def lev : Expr := .arg 3
def norm : Expr := .arg 4
def delta : Expr := .arg 5
def mass : Expr := .arg 6
def dep : Expr := .arg 7
def C : Expr := separation sizeM norm delta
def D : Expr := densityExpr sizeM sizeN sizeE norm delta*mass
def L : Expr := (4*dep)*((1+80*(sizeM*C)*lev)*D)

@[simp] theorem mean_plus (f : Fin 8→ℚ) (a b : Expr) :
    CellExpr.mean f (a+b)=CellExpr.mean f a+CellExpr.mean f b:=rfl
@[simp] theorem mean_times (f : Fin 8→ℚ) (a b : Expr) :
    CellExpr.mean f (a*b)=CellExpr.mean f a*CellExpr.mean f b:=rfl
@[simp] theorem mean_divide (f : Fin 8→ℚ) (a b : Expr) :
    CellExpr.mean f (a/b)=CellExpr.mean f a/CellExpr.mean f b:=rfl
@[simp] theorem mean_nat (f : Fin 8→ℚ) (n : ℕ) :
    CellExpr.mean f (OfNat.ofNat n : Expr)=(n:ℚ):=rfl

theorem pw_read (p : Expr) (f : Fin 8→ℚ) (k : ℕ) :
    CellExpr.mean f (pw p k)=(CellExpr.mean f p)^k := by
  induction k with
  | zero=>change (1:ℚ)=(CellExpr.mean f p)^0;rw [pow_zero]
  | succ k ih=>
    change CellExpr.mean f (pw p k)*CellExpr.mean f p=_
    rw [ih,pow_succ]

theorem scale_read (M b : Expr) (f : Fin 8→ℚ) (m : ℕ) (h : CellExpr.mean f M=(m:ℚ)) :
    CellExpr.mean f (scale M b)=scalePrice m (CellExpr.mean f b) := by
  simp [scale,CellExpr.mean,CellOp.mean,pw_read,h,scalePrice]

theorem bump_read (M b : Expr) (f : Fin 8→ℚ) (m : ℕ) (h : CellExpr.mean f M=(m:ℚ)) :
    CellExpr.mean f (bump M b)=bumpPrice m (CellExpr.mean f b) := by
  simp [bump,hi,CellExpr.mean,CellOp.mean,pw_read,h,scale_read M b f m h,bumpPrice]

theorem density_read (M N edges b Δ : Expr) (f : Fin 8→ℚ) (m n e : ℕ)
    (hM : CellExpr.mean f M=m) (hN : CellExpr.mean f N=n) (hE : CellExpr.mean f edges=e) :
    CellExpr.mean f (densityExpr M N edges b Δ)=density m n e (CellExpr.mean f b) (CellExpr.mean f Δ) := by
  simp [densityExpr,hi,CellExpr.mean,CellOp.mean,hM,hN,hE,scale_read M b f m hM,bump_read M b f m hM,density,Nat.cast_mul,Nat.cast_add]

theorem separation_read (M b Δ : Expr) (f : Fin 8→ℚ) (m : ℕ) (h : CellExpr.mean f M=(m:ℚ)) :
    CellExpr.mean f (separation M b Δ)=100*(CellExpr.mean f b)^2*(1+ampScale (CellExpr.mean f Δ) m) := by
  simp [separation,CellExpr.mean,CellOp.mean,pw_read,h,ampScale]

def inWords (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) : Fin 8→Fraction×ℕ :=
  ![qNat M,qNat N,qNat e,qNat l,b,Δ,K,intTape ((floorLogPlus (2*tests*points)).1+extra,(floorLogPlus (2*tests*points)).2+extra+2)]

def runAll (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) :=
  let input:=inWords M N e l tests points extra b Δ K
  (certifyRead (CellExpr.run input C),certifyRead (CellExpr.run input D),certifyRead (CellExpr.run input L))

def inValues (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) : Fin 8→ℚ :=
  ![(M:ℚ),(N:ℚ),(e:ℚ),(l:ℚ),b.1.read,Δ.1.read,K.1.read,((Nat.log 4 (2*tests*points)+1+extra:ℕ):ℚ)]

theorem inWords_read (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ)
    (i : Fin 8) : (inWords M N e l tests points extra b Δ K i).1.read=
      inValues M N e l tests points extra b Δ K i := by
  fin_cases i <;> simp [inWords,inValues,qNat_read,(intTape_spec _).2,floorLogPlus_read]

theorem C_mean (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) :
    CellExpr.mean (inValues M N e l tests points extra b Δ K) C=
      100*b.1.read^2*(1+ampScale Δ.1.read M) := by
  unfold C
  rw [separation_read sizeM norm delta _ M]
  · rfl
  · rfl

theorem D_mean (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) :
    CellExpr.mean (inValues M N e l tests points extra b Δ K) D=
      density M N e b.1.read Δ.1.read*K.1.read := by
  unfold D
  change CellExpr.mean _ (densityExpr sizeM sizeN sizeE norm delta)*CellExpr.mean _ mass=_
  rw [density_read sizeM sizeN sizeE norm delta _ M N e]
  · rfl
  · rfl
  · rfl
  · rfl

theorem L_mean (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) :
    CellExpr.mean (inValues M N e l tests points extra b Δ K) L=
      limit M N e l tests points extra b.1.read Δ.1.read K.1.read := by
  unfold L limit
  simp only [CellExpr.mean,CellOp.mean,C_mean,D_mean]
  simp [dep,sizeM,lev,inValues,Nat.cast_add,CellExpr.mean]

theorem runAll_spec (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ) (w k : ℕ)
    (H : ∀ i,(inWords M N e l tests points extra b Δ K i).1.valid ∧
      (inWords M N e l tests points extra b Δ K i).1.width≤w ∧
      (inWords M N e l tests points extra b Δ K i).2≤k) :
    let R:=runAll M N e l tests points extra b Δ K
    CertifiedTape R.1.1 ∧ R.1.1.read=100*b.1.read^2*(1+ampScale Δ.1.read M) ∧
    CertifiedTape R.2.1.1 ∧ R.2.1.1.read=density M N e b.1.read Δ.1.read*K.1.read ∧
    CertifiedTape R.2.2.1 ∧ R.2.2.1.read=limit M N e l tests points extra b.1.read Δ.1.read K.1.read ∧
    R.1.2≤(CellExpr.limits w k C).2+invBill (CellExpr.limits w k C).1+3 ∧
    R.2.1.2≤(CellExpr.limits w k D).2+invBill (CellExpr.limits w k D).1+3 ∧
    R.2.2.2≤(CellExpr.limits w k L).2+invBill (CellExpr.limits w k L).1+3 := by
  let input:=inWords M N e l tests points extra b Δ K
  let values:=inValues M N e l tests points extra b Δ K
  have E (i : Fin 8) : (input i).1.valid ∧ (input i).1.read=values i ∧ (input i).1.width≤w ∧ (input i).2≤k:=
    ⟨(H i).1,inWords_read M N e l tests points extra b Δ K i,(H i).2.1,(H i).2.2⟩
  have A:=C.run_spec input values w k E
  have B:=D.run_spec input values w k E
  have F:=L.run_spec input values w k E
  have AC:=certifyRead_good (CellExpr.run input C) (CellExpr.mean values C) ⟨A.1,A.2.1⟩
  have BC:=certifyRead_good (CellExpr.run input D) (CellExpr.mean values D) ⟨B.1,B.2.1⟩
  have FC:=certifyRead_good (CellExpr.run input L) (CellExpr.mean values L) ⟨F.1,F.2.1⟩
  exact ⟨AC.1, AC.2.trans (C_mean M N e l tests points extra b Δ K),
    BC.1,BC.2.trans (D_mean M N e l tests points extra b Δ K),FC.1,FC.2.trans (L_mean M N e l tests points extra b Δ K),
    (certifyRead_work _ _ _ A.2.2.1 A.2.2.2).2,(certifyRead_work _ _ _ B.2.2.1 B.2.2.2).2,
    (certifyRead_work _ _ _ F.2.2.1 F.2.2.2).2⟩

#print axioms runAll_spec
#print axioms density_read
#print axioms separation_read
end LimitCircuit
end KiwiLean.R412.BitWork
