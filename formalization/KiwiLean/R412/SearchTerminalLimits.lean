import KiwiLean.R412.SearchTerminalBumpWires
import KiwiLean.R412.SearchStaticLog
import KiwiLean.R412.RationalLimit

/-! Literal deterministic overload parameters. Every rational
operation is a measured word operation; powers here are fixed
integer exponents, and the sole logarithm has polynomially bounded
integer argument. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation.Exact Routing.Diagram.Search.StaticMeter

def qConst (q : ℚ) : Fraction×ℕ := (bitsOf q,1)
def qNat (n : ℕ) : Fraction×ℕ := intTape (n,1)
def qPlus := addPaid
def qTimes := timesPaid
def qDiv := quotientPaid
def qMax := maximumPaid
def qPow (q : Fraction×ℕ) : ℕ→Fraction×ℕ
  | 0=>qConst 1
  | n+1=>qTimes (qPow q n) q

theorem qConst_read (r : ℚ) : (qConst r).1.read=r:=bitsOf_read _
theorem qNat_read (n : ℕ) : (qNat n).1.read=n:=(intTape_spec (n,1)).2
theorem qConst_cert (r : ℚ) : CertifiedTape (qConst r).1:=certified_bits _
theorem qNat_cert (n : ℕ) : CertifiedTape (qNat n).1:=(intTape_spec (n,1)).1

theorem qPow_spec (q : Fraction×ℕ) (n : ℕ) :
    CertifiedTape (qPow q n).1 ∧ (qPow q n).1.read=q.1.read^n := by
  induction n with
  | zero=>exact ⟨qConst_cert 1,by simp [qPow,qConst_read]⟩
  | succ n ih=>
    refine ⟨timesPaid_cert ..,?_⟩
    rw [qPow,qTimes,timesPaid_read,ih.2,pow_succ]

def terminalScalePrice (M b : Fraction×ℕ) :=
  qTimes (qPow (qTimes (qConst 100000000) M) 12)
    (qTimes (qTimes (qConst 24000000000000) (qPow M 3)) (qPow b 3))

def terminalBumpPrice (M b : Fraction×ℕ) :=
  let α:=qDiv (qConst 1) (qTimes (qConst 100) M)
  let θ:=qDiv (qDiv α (qTimes (qConst 100000) b)) (qTimes (qTimes (qConst 1000) (qPow b 2)) M)
  qMax (qDiv (qTimes (qTimes (qPow M 5) (qConst 600)) (qPow (qTimes (qConst 100000000) M) 12)) θ)
    (qTimes (qTimes (qPow M 2) (qConst 4)) (terminalScalePrice M b))

def terminalDensity (M N edges b Δ : Fraction×ℕ) :=
  let ε:=qDiv (qDiv (qDiv (qConst 1) (qTimes (qConst 100) M)) (qTimes (qConst 100000) b)) (qTimes (qConst 10) b)
  let c:=qTimes (qConst 1000000) Δ
  let z:=qTimes edges (qConst 2)
  let p:=qTimes z (qDiv (qTimes (qTimes (qConst 18000000) c) b) ε)
  let w:=qTimes (qTimes (qPlus N (qConst 1)) z) (qDiv (qConst 200) ε)
  let t:=qPlus (qTimes (qTimes (qConst 2) c) b) (qTimes (qConst 200) Δ)
  qPlus w (qTimes t (qMax (qTimes (qConst 20) (terminalScalePrice M b))
    (qTimes (qPlus N (qConst 1)) (qPlus p (terminalBumpPrice M b)))))

def terminalAmpScale (Δ M : Fraction×ℕ) := qTimes (qTimes (qConst 10) (qTimes (qConst 1000000) Δ)) M
def terminalSeparation (b Δ M : Fraction×ℕ) :=
  qTimes (qTimes (qConst 100) (qPow b 2)) (qPlus (qConst 1) (terminalAmpScale Δ M))

def floorLogPlus (t : ℕ) : ℕ×ℕ :=
  let a:=ceilingLog 4 (t+1)
  (max 1 a.1,a.2+a.1+3)

theorem floorLogPlus_read (t : ℕ) : (floorLogPlus t).1=Nat.log 4 t+1 := by
  have E:(floorLogPlus t).1=max 1 (Nat.clog 4 (t+1)):=by simp [floorLogPlus,ceilingLog_val]
  rw [E]
  cases t with
  | zero=>decide
  | succ t=>
    have H : 0<t+1:=by omega
    have le : Nat.clog 4 (t+1+1)≤Nat.log 4 (t+1)+1 := by
      apply (Nat.clog_le_iff_le_pow (by decide : 1<4)).mpr
      exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide : 1<4) (by omega : t+1≠0)).mp (Nat.lt_succ_self _))
    have lt : Nat.log 4 (t+1)<Nat.clog 4 (t+1+1) := by
      apply (Nat.lt_clog_iff_pow_lt (by decide : 1<4)).mpr
      have P:=Nat.pow_log_le_self 4 (by omega : t+1≠0)
      omega
    omega

def terminalLimit (M N edges l tests points extra : ℕ) (b Δ K : Fraction×ℕ) :=
  let C:=terminalSeparation b Δ (qNat M)
  let B:=qTimes (terminalDensity (qNat M) (qNat N) (qNat edges) b Δ) K
  let depth:=floorLogPlus (2*tests*points)
  let depthQ:=intTape (depth.1+extra,depth.2+extra+2)
  qTimes (qTimes (qConst 4) depthQ)
    (qTimes (qPlus (qConst 1) (qTimes (qTimes (qConst 80) (qTimes (qNat M) C)) (qNat l))) B)

@[simp] theorem qPlus_cert (a b : Fraction×ℕ) : CertifiedTape (qPlus a b).1:=addPaid_cert ..
@[simp] theorem qTimes_cert (a b : Fraction×ℕ) : CertifiedTape (qTimes a b).1:=timesPaid_cert ..
@[simp] theorem qDiv_cert (a b : Fraction×ℕ) : CertifiedTape (qDiv a b).1:=(quotientPaid_spec a b).1
@[simp] theorem qMax_cert {a b : Fraction×ℕ} (ha : CertifiedTape a.1) (hb : CertifiedTape b.1) :
    CertifiedTape (qMax a b).1:=maximumPaid_cert ha hb
@[simp] theorem qPlus_read {a b : Fraction×ℕ} (ha : CertifiedTape a.1) (hb : CertifiedTape b.1) :
    (qPlus a b).1.read=a.1.read+b.1.read:=addPaid_read ha hb
@[simp] theorem qTimes_read (a b : Fraction×ℕ) : (qTimes a b).1.read=a.1.read*b.1.read:=timesPaid_read ..
@[simp] theorem qDiv_read (a b : Fraction×ℕ) : (qDiv a b).1.read=a.1.read/b.1.read:=(quotientPaid_spec a b).2
@[simp] theorem qMax_read {a b : Fraction×ℕ} (ha : CertifiedTape a.1) (hb : CertifiedTape b.1) :
    (qMax a b).1.read=max a.1.read b.1.read:=maximumPaid_read ha hb
@[simp] theorem qPow_cert (p : Fraction×ℕ) (n : ℕ) : CertifiedTape (qPow p n).1:=(qPow_spec p n).1
@[simp] theorem qPow_read (p : Fraction×ℕ) (n : ℕ) : (qPow p n).1.read=p.1.read^n:=(qPow_spec p n).2
attribute [simp] qConst_read qNat_read qConst_cert qNat_cert

@[simp] theorem terminalScalePrice_cert (M b : Fraction×ℕ) : CertifiedTape (terminalScalePrice M b).1:=by unfold terminalScalePrice;exact qTimes_cert ..
@[simp] theorem terminalBumpPrice_cert (M b : Fraction×ℕ) : CertifiedTape (terminalBumpPrice M b).1:=by unfold terminalBumpPrice;apply qMax_cert <;> simp
@[simp] theorem terminalDensity_cert (M N edges b Δ : Fraction×ℕ) : CertifiedTape (terminalDensity M N edges b Δ).1:=by unfold terminalDensity;exact qPlus_cert ..
@[simp] theorem terminalAmpScale_cert (Δ M : Fraction×ℕ) : CertifiedTape (terminalAmpScale Δ M).1:=by unfold terminalAmpScale;exact qTimes_cert ..
@[simp] theorem terminalSeparation_cert (b Δ M : Fraction×ℕ) : CertifiedTape (terminalSeparation b Δ M).1:=by unfold terminalSeparation;exact qTimes_cert ..

theorem terminalScalePrice_read (M : ℕ) (b : Fraction×ℕ) :
    (terminalScalePrice (qNat M) b).1.read=scalePrice M b.1.read := by
  simp [terminalScalePrice,scalePrice]

theorem terminalBumpPrice_read (M : ℕ) (b : Fraction×ℕ) :
    (terminalBumpPrice (qNat M) b).1.read=bumpPrice M b.1.read := by
  simp [terminalBumpPrice,bumpPrice,terminalScalePrice_read]

theorem terminalDensity_read (M N e : ℕ) (b Δ : Fraction×ℕ) :
    (terminalDensity (qNat M) (qNat N) (qNat e) b Δ).1.read=density M N e b.1.read Δ.1.read := by
  simp [terminalDensity,density,terminalScalePrice_read,terminalBumpPrice_read]

theorem terminalAmpScale_read (d : Fraction×ℕ) (M : ℕ) :
    (terminalAmpScale d (qNat M)).1.read=ampScale d.1.read M := by
  simp [terminalAmpScale,ampScale]

theorem terminalSeparation_read (b d : Fraction×ℕ) (M : ℕ) :
    (terminalSeparation b d (qNat M)).1.read=100*b.1.read^2*(1+ampScale d.1.read M) := by
  simp [terminalSeparation,terminalAmpScale_read]

theorem terminalLimit_read (M N e l tests points extra : ℕ) (b Δ K : Fraction×ℕ)
    (_hK : CertifiedTape K.1) :
    (terminalLimit M N e l tests points extra b Δ K).1.read=limit M N e l tests points extra b.1.read Δ.1.read K.1.read := by
  unfold terminalLimit limit
  simp only [qPlus_read,qTimes_read,qConst_read,qNat_read,qConst_cert,qTimes_cert,
    terminalSeparation_read,terminalDensity_read,
    (intTape_spec _).2,floorLogPlus_read]
  push_cast
  ring

#print axioms terminalScalePrice_read
#print axioms terminalBumpPrice_read
#print axioms terminalDensity_read
#print axioms floorLogPlus_read
#print axioms terminalSeparation_read
#print axioms terminalLimit_read
end KiwiLean.R412.BitWork
