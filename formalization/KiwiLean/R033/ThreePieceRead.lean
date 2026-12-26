import KiwiLean.R033.ShiftedKacRead
/-! An exact pathwise identity for the original coefficient order and its
reverse. The same parity sign applies to both ends precisely because the
actual target degree is even. No Gaussian approximation or conditioning
enters this identity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def threePiece (n H:ℕ)(L R M:ℕ→ℝ)(j:ℕ):ℝ:=
  if j<H then L j else if n-j<H then R (n-j) else M j

theorem three_piece_sum (n H:ℕ)(h:2*H≤n)(L R M w:ℕ→ℝ):
    (∑j∈range (n+1), w j*threePiece n H L R M j)=
    (∑j∈range H,w j*L j)+(∑j∈Finset.Icc H (n-H),w j*M j)+
    (∑j∈range H,w (n-j)*R j):=by
  let f:=fun j=>w j*threePiece n H L R M j
  let c:=n-H+1
  have hc:H≤c:=by dsimp only [c];omega
  have cn:c≤n+1:=by dsimp only [c];omega
  have front:(∑j∈range H,f j)=(∑j∈range H,w j*L j):=by
    apply Finset.sum_congr rfl
    intro j hj;simp only [f,threePiece,ite_eq_left (Finset.mem_range.mp hj)]
  have mid:Finset.Ico H c=Finset.Icc H (n-H):=by ext i;simp only [Finset.mem_Ico,Finset.mem_Icc,c];omega
  have middle:(∑j∈Finset.Ico H c,f j)=(∑j∈Finset.Icc H (n-H),w j*M j):=by
    rw [mid];apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hj
    simp only [f,threePiece,ite_eq_right (not_lt.mpr hl),ite_eq_right (show ¬n-j<H by omega)]
  have back:(∑j∈Finset.Ico c (n+1),f j)=(∑j∈range H,w (n-j)*R j):=by
    apply Finset.sum_bij (fun j _=>n-j)
    · intro j hj;obtain ⟨j1,j2⟩:=Finset.mem_Ico.mp hj
      apply Finset.mem_range.mpr;dsimp only [c] at j1;omega
    · intro i hi j hj eq
      obtain ⟨_,i2⟩:=Finset.mem_Ico.mp hi
      obtain ⟨_,j2⟩:=Finset.mem_Ico.mp hj
      omega
    · intro j hj;have jh:=Finset.mem_range.mp hj
      refine ⟨n-j,Finset.mem_Ico.mpr ?_,?_⟩ <;>try dsimp only [c]
      all_goals omega
    · intro j hj
      obtain ⟨j1,j2⟩:=Finset.mem_Ico.mp hj
      dsimp only [c] at j1
      simp only [f,threePiece,ite_eq_right (show ¬j<H by omega),ite_eq_left (show n-j<H by omega),
        show n-(n-j)=j by omega]
  change (∑j∈range (n+1),f j)=_
  rw [←Finset.sum_range_add_sum_Ico f cn,←Finset.sum_range_add_sum_Ico f hc,front,middle,back]

theorem even_reverse_power {n j:ℕ}(hn:Even n)(hj:j≤n){s:ℝ}(hs:s^2=1):s^(n-j)=s^j:=by
  obtain ⟨k,hk⟩:=hn
  have hN:n=2*k:=by omega
  have A:s^(n-j)*s^j=1:=by rw [←pow_add,Nat.sub_add_cancel hj,hN,pow_mul,hs,one_pow]
  have B:s^j*s^j=1:=by rw [←sq,←pow_mul,Nat.mul_comm j 2,pow_mul,hs,one_pow]
  calc _ = s^(n-j)*(s^j*s^j):=by rw [B,mul_one]
       _ = (s^(n-j)*s^j)*s^j:=(mul_assoc ..).symm
       _ = _:=by rw [A,one_mul]

theorem three_piece_Kac {n H:ℕ}(hn:Even n)(h:2*H≤n)(L R M:ℕ→ℝ){s:ℝ}(hs:s^2=1)(t:ℝ):
    shiftedKacRead (n+1) (threePiece n H L R M) s t=
      (∑j∈range H,pulse t ((j:ℝ)+2)*(s^j*L j))+
      (∑j∈Finset.Icc H (n-H),pulse t ((j:ℝ)+2)*(s^j*M j))+
      (∑j∈range H,pulse t ((n:ℝ)+4-((j:ℝ)+2))*(s^j*R j)):=by
  let w:=fun j:ℕ=>pulse t ((j:ℝ)+2)*s^j
  have b:=three_piece_sum n H h L R M w
  have wback(j:ℕ)(hj:j∈range H):w (n-j)=pulse t ((n:ℝ)+4-((j:ℝ)+2))*s^j:=by
    have le:j≤n:=by have:=Finset.mem_range.mp hj;omega
    unfold w;rw [even_reverse_power hn le hs,pulse_shifted_reversal le]
  calc _ = ∑j∈range (n+1),w j*threePiece n H L R M j:=by
           unfold shiftedKacRead;apply Finset.sum_congr rfl;intro j _;dsimp only [w];ring
       _ = _:=b
       _ = _:=by
         congr 1
         · congr 1 <;>apply Finset.sum_congr rfl <;>intro j _ <;>dsimp only [w] <;>ring
         · apply Finset.sum_congr rfl;intro j hj;rw [wback j hj];ring
#print axioms three_piece_sum
#print axioms three_piece_Kac
end KiwiLean.R033
