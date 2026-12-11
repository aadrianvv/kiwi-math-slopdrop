import KiwiLean.PavingExtremal.Wave49_1Bounds

namespace KiwiLean.Wave49_1

theorem choose_loss (a d k : ℕ) :
    (a+d).choose (k+1) ≤ a.choose (k+1)+d*(a+d).choose k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.choose_le_choose k (show a+d≤a+(d+1) by omega)
    rw [show a+(d+1)=a+d+1 by omega,Nat.choose_succ_succ']
    have h' := ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d h) _)
    rw [show a+(d+1)=a+d+1 by omega] at h'
    rw [Nat.add_mul,one_mul]
    rw [show a+(d+1)=a+d+1 by omega] at h
    omega

theorem choose_loss_sharp (a d k : ℕ) (hd : 0<d) :
    (a+d).choose (k+1) ≤ a.choose (k+1)+d*(a+d-1).choose k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [show a+(t+1)=a+t+1 by omega,Nat.choose_succ_succ',Nat.add_sub_cancel,
    Nat.succ_mul]
  have := choose_loss a t k
  omega

theorem choose_large_strict (N r s : ℕ) (hr : 3≤r) (hN : 8*r*r≤N)
    (hs : 3≤s) (hsr : s<2*r) :
    2*(N-2).choose (r-1)+(N-2).choose (r-2) <
      s*(N-s).choose (r-1) := by
  have hrsq : 8*r≤8*r*r := by nlinarith
  have ht₁ : 4*(s-2)*(r-1)<N-2 := by
    have H := Nat.mul_le_mul_right (r-1) (show 4*(s-2)≤8*(r-1) by omega)
    have hR : r-1+1=r := by omega
    have hh : 8*(r-1)*(r-1)+2<8*r*r := by nlinarith
    omega
  have ht₂ : 4*(r-1)<N-r := by omega
  let M := N-2
  let k := r-2
  let X := M.choose (k+1)
  let Y := (N-s).choose (k+1)
  let Z := M.choose k
  change 2*M.choose (r-1)+M.choose (r-2)<s*(N-s).choose (r-1)
  have hrk : r-1=k+1 := by dsimp [k]; omega
  rw [hrk]
  change 2*X+Z<s*Y
  have hX : 0<X := Nat.choose_pos (show k+1≤M by dsimp [k,M]; omega)
  have eqZ := Nat.choose_succ_right_eq M k
  change X*(k+1) = Z*(M-k) at eqZ
  have hZ : 4*Z<X := by
    by_contra! hn
    have h := Nat.mul_le_mul_right (k+1) hn
    have hp : 4*(k+1)<M-k := by dsimp [M,k]; omega
    have hzp : 0<Z := Nat.choose_pos (show k≤M by dsimp [k,M]; omega)
    have HH := Nat.mul_lt_mul_of_pos_left hp hzp
    nlinarith only [h,HH,eqZ]
  let d := s-2
  let T := (M-1).choose k
  have hd : 0<d := by dsimp [d]; omega
  have hsum : N-s+d=M := by dsimp [M,d]; omega
  have hlo := choose_loss_sharp (N-s) d k hd
  rw [hsum] at hlo
  change X≤Y+d*T at hlo
  have eqT : M*T = (k+1)*X := by
    have eq := Nat.choose_mul_succ_eq (M-1) k
    have e1 : M-1+1=M := by dsimp [M]; omega
    rw [e1] at eq
    change T*M = Z*(M-k) at eq
    nlinarith only [eq,eqZ]
  have hT : 4*d*T<X := by
    have heq : (4*d*T)*M = (4*d*(k+1))*X := by
      calc
        (4*d*T)*M = (4*d)*(M*T) := by ring
        _ = _ := by rw [eqT]; ring
    have hp : 4*d*(k+1)<M := by simpa only [M,d,←hrk] using ht₁
    have h := Nat.mul_lt_mul_of_pos_right hp hX
    rw [←heq,mul_comm M X] at h
    exact Nat.lt_of_mul_lt_mul_right h
  rw [Nat.mul_assoc] at hT
  have hY : 3*Y≤s*Y := Nat.mul_le_mul_right _ hs
  omega


theorem too_many_outsides {E : Type*} [DecidableEq E] [Fintype E] {r : ℕ}
    (P : Hyperplanes E r) (hr : 3≤r) (hN : 8*r*r≤Fintype.card E)
    (H : Finset E) (hH : H∈P.blocks)
    (hmax : ∀ F∈P.blocks,F.card≤H.card)
    (hs : 3≤Fintype.card E-H.card) :
    2*(Fintype.card E-2).choose (r-1)+(Fintype.card E-2).choose (r-2) <
      (bases P).card := by
  let N := Fintype.card E
  let s := N-H.card
  have hh : H.card≤N := by simpa [N] using Finset.card_le_univ H
  have hsh : N-s=H.card := by dsimp [s]; omega
  by_cases ht : s<2*r
  · have hc := choose_large_strict N r s hr hN hs ht
    rw [hsh] at hc
    exact hc.trans_le (single_outside_bound P (by omega) hH)
  · have ha := complement_scaled_bound P (by omega) (P.size_low H hH) hh hmax
    change s*N.choose (r-1)≤r*(bases P).card at ha
    have hb := Nat.mul_le_mul_right (N.choose (r-1)) (show 2*r≤s by omega)
    have hc : 2*N.choose (r-1)≤(bases P).card := by
      have he : (2*r)*N.choose (r-1) = r*(2*N.choose (r-1)) := by ring
      rw [he] at hb
      exact Nat.le_of_mul_le_mul_left (hb.trans ha) (by omega)
    let M := N-2
    let k := r-2
    have hrk : k+1=r-1 := by dsimp [k]; omega
    change 8*r*r≤N at hN
    have hMm : M+1≤N := by
      dsimp [M]
      have e : r≤8*r*r := by nlinarith
      omega
    have mon := Nat.choose_le_choose (k+1) hMm
    rw [Nat.choose_succ_succ'] at mon
    have pos : 0<M.choose k := by
      apply Nat.choose_pos
      dsimp [M,k]
      have : r≤8*r*r := by nlinarith
      omega
    rw [←hrk] at hc ⊢
    change 2*M.choose (k+1)+M.choose k < (bases P).card
    omega

#print axioms choose_large_strict
#print axioms too_many_outsides
end KiwiLean.Wave49_1
