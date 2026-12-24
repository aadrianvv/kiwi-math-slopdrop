import KiwiLean.R412.SearchStaticNatural
/-! Compute the least integer scale exponent by bounded multiplication.
There is no assumed logarithm/power evaluator, and an arbitrary failed
scale query does not make the running magnitude exceed b times the target. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
def logLoop (b t:ℕ) : ℕ→ℕ→ℕ×ℕ
  | 0,_ => (0,1)
  | fuel+1,p=>let a:=unaryLE t p
               if a.1 then (0,a.2+3) else
               let q:=unaryMul b p;let z:=logLoop b t fuel q.1
               (z.1+1,a.2+q.2+z.2+6)
theorem logLoop_hits (b t f p k:ℕ) (kf:k≤f) (hit:t≤p*b^k) (low:∀ j,j<k→p*b^j<t) :
    (logLoop b t f p).1=k := by
  induction f generalizing p k with
  | zero=>
    have h:k=0:=by omega
    rw [h];rfl
  | succ f ih=>
    cases k with
    | zero=>have H:t≤p:=by simpa using hit
            simp [logLoop,(unaryLE_val ..).1,H]
    | succ k=>
      have H:=low 0 (Nat.zero_lt_succ _);simp only [pow_zero,mul_one] at H
      have u:∀j:ℕ,b*p*b^j=p*b^(j+1):=by intro j;ring
      simp only [logLoop,(unaryLE_val ..).1,decide_eq_true_eq,not_le.mpr H,ite_false,(unaryMul_val ..).1]
      apply congrArg Nat.succ
      exact ih (b*p) k (by omega) ((u k).symm ▸ hit) (fun j hj=>(u j).symm ▸ low _ (Nat.succ_lt_succ hj))
def logTick (b t:ℕ) := 2*t+1+(1+t*(2*b+4))+7
theorem logLoop_work (b t f p:ℕ) : (logLoop b t f p).2≤2*t+4+f*logTick b t := by
  induction f generalizing p with
  | zero=>simp [logLoop]
  | succ f ih=>
    have H:=(unaryLE_val t p).2
    rw [Nat.succ_mul f (logTick b t)]
    by_cases ok:t≤p
    · simp only [logLoop,(unaryLE_val ..).1,ok,decide_true,ite_true];omega
    have M:=(unaryMul_val b p).2;have P:=Nat.mul_le_mul_right (2*b+4) (Nat.le_of_lt (lt_of_not_ge ok))
    have Z:=ih (unaryMul b p).1
    simp only [logLoop,(unaryLE_val ..).1,ok,decide_false,Bool.false_eq_true,ite_false]
    unfold logTick at ⊢ Z;omega
def ceilingLog (b t:ℕ) :=
  let v:=unaryLE b 1
  if v.1 then (0,v.2+3) else let z:=logLoop b t t 1;(z.1,v.2+z.2+4)
theorem ceilingLog_val (b t:ℕ) : (ceilingLog b t).1=Nat.clog b t := by
  by_cases H:b≤1
  · simp [ceilingLog,(unaryLE_val ..).1,H,Nat.clog_of_left_le_one H]
  have hb:1<b:=by omega
  have C:Nat.clog b t≤t:=Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb t))
  have A: t≤1*b^Nat.clog b t:=by simpa only [one_mul] using Nat.le_pow_clog hb t
  have L (j:ℕ) (hj:j<Nat.clog b t) : 1*b^j<t := by simpa only [one_mul] using (Nat.lt_clog_iff_pow_lt hb).mp hj
  simpa only [ceilingLog,(unaryLE_val ..).1,H,decide_false,Bool.false_eq_true,ite_false] using logLoop_hits b t t 1 _ C A L
theorem ceilingLog_work (b t:ℕ) : (ceilingLog b t).2≤2*b+1+(2*t+4+t*logTick b t)+4 := by
  have H:=(unaryLE_val b 1).2;have Z:=logLoop_work b t t 1
  cases E:(unaryLE b 1).1 <;> simp only [ceilingLog,E,Bool.false_eq_true,ite_false,ite_true] <;> omega
def unarySub : ℕ→ℕ→ℕ×ℕ
  | a,0 => (a,1)
  | 0,_+1 => (0,1)
  | a+1,b+1 =>let p:=unarySub a b;(p.1,p.2+2)
theorem unarySub_val (a b:ℕ) : (unarySub a b).1=a-b ∧ (unarySub a b).2≤2*b+1 := by
  induction b generalizing a with
  | zero=>simp [unarySub]
  | succ b ih=>cases a with
    | zero=>simp [unarySub]
    | succ a=>simp only [unarySub,Nat.succ_sub_succ_eq_sub,(ih a).1];exact ⟨trivial,by have H:=(ih a).2;omega⟩
#print axioms ceilingLog_val
#print axioms ceilingLog_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
