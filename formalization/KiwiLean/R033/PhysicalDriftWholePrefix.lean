import KiwiLean.R033.PhysicalDriftPrefix
import KiwiLean.R033.MaximalPath
import KiwiLean.R033.ThreeOrderingLaw
/-! Literal three-piece original word: one left prefix, its actual middle,
and the opposite reversed prefix. A common deterministic budget controls
both complete original orientations, with every partial prefix included. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset Real

def wholeDriftWord (n h:ℕ)(a b c:ℕ→ℝ)(j:ℕ):ℝ:=
  if j<h then a j else if n-j<h then b (n-j) else c j

theorem wholeDriftWord_eq {X:Type*}(P:X→ℕ→ℝ)(n h:ℕ)(z:Fin 3→X)(i:Fin (n+1)):
    wholeDriftWord n h (P (z 0)) (P (z 1)) (P (z 2)) i.val=wholeEndRead P n h z i:=by
  unfold wholeDriftWord wholeEndRead endSite
  split_ifs <;>rfl

private theorem backwards_pref (v:ℕ→ℝ){m k:ℕ}(mk:m≤k):
    pref (fun j=>v (k-1-j)) m=pref v k-pref v (k-m):=by
  let f:=fun j:ℕ=>v (k-m+j)
  have rev:pref (fun j=>v (k-1-j)) m=∑j∈range m,f j:=by
    rw [←sum_range_reflect f m]
    exact sum_congr rfl (fun i hi=>congrArg v (by have b:=mem_range.mp hi;omega))
  have e:pref v k=pref v (k-m)+(∑j∈range m,f j):=by
    change (∑j∈range k,v j)=_
    conv_lhs=>rw [show k=k-m+m by omega]
    exact sum_range_add v _ _
  rw [rev,e];ring

def wholeMiddleAbs (n h:ℕ)(c:ℕ→ℝ):ℝ:=∑i∈range (n+1-2*h),|c (h+i)|

theorem whole_drift_prefix_control (n h H k:ℕ)(hp:0<h)(split:2*h≤n+1)(kn:k≤n+1)
    (a b c:ℕ→ℝ){A B:ℝ}(a0:0≤A)(b0:0≤B)
    (ha:∀j,j≤h→|pref a j|≤((H:ℝ)+j)*A)(hb:∀j,j≤h→|pref b j|≤((H:ℝ)+j)*B):
    abs (pref (wholeDriftWord n h a b c) k)≤((H:ℝ)+k)*(2*(A+B)+wholeMiddleAbs n h c/h):=by
  let u:=wholeDriftWord n h a b c
  let l:=n+1-2*h
  let M:=wholeMiddleAbs n h c
  have m0:0≤M:=sum_nonneg fun _ _=>abs_nonneg _
  have eq:n+1=h+l+h:=by dsimp only [l];omega
  have left(j:ℕ)(jh:j≤h):pref u j=pref a j:=by
    unfold pref;apply sum_congr rfl;intro i hi
    exact ite_eq_left ((mem_range.mp hi).trans_le jh)
  have right(j:ℕ)(jh:j≤h):abs (pref (fun i=>b (h-1-i)) j)≤2*((H:ℝ)+h)*B:=by
    rw [backwards_pref b jh]
    have B1:=hb h le_rfl
    have B2:=hb (h-j) (Nat.sub_le ..)
    have C:(H:ℝ)+(h-j:ℕ)≤(H:ℝ)+h:=by exact add_le_add_right (by exact_mod_cast Nat.sub_le h j) _
    exact (abs_sub _ _).trans ((add_le_add B1 (B2.trans (mul_le_mul_of_nonneg_right C b0))).trans_eq (by ring))
  have middle(j:ℕ)(jl:j≤l):abs (pref (fun i=>u (h+i)) j)≤M:=by
    have e:pref (fun i=>u (h+i)) j=∑i∈range j,c (h+i):=by
      unfold pref;apply sum_congr rfl;intro i hi
      have il:= (mem_range.mp hi).trans_le jl
      change (if h+i<h then a (h+i) else if n-(h+i)<h then b (n-(h+i)) else c (h+i))=c (h+i)
      rw [ite_eq_right (by omega:¬h+i<h),ite_eq_right (by omega:¬n-(h+i)<h)]
    rw [e]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (range_mono jl) (fun i _ _=>abs_nonneg _))
  have rightU(j:ℕ)(jh:j≤h):pref (fun i=>u (h+l+i)) j=pref (fun i=>b (h-1-i)) j:=by
    unfold pref;apply sum_congr rfl;intro i hi
    have il: i<h:=(mem_range.mp hi).trans_le jh
    change (if h+l+i<h then a (h+l+i) else if n-(h+l+i)<h then b (n-(h+l+i)) else c (h+l+i))=b (h-1-i)
    rw [ite_eq_right (by omega:¬h+l+i<h),ite_eq_left (by omega:n-(h+l+i)<h)]
    congr 1;omega
  change |pref u k|≤((H:ℝ)+k)*(2*(A+B)+M/h)
  by_cases kh:k≤h
  · rw [left k kh]
    exact (ha k kh).trans (mul_le_mul_of_nonneg_left (by linarith only [a0,b0,div_nonneg m0 (Nat.cast_nonneg h)]) (by positivity))
  · have hk:h≤k:=by omega
    have castH:(h:ℝ)≤k:=by exact_mod_cast hk
    have hp':0<(h:ℝ):=by exact_mod_cast hp
    have midprice:M≤((H:ℝ)+k)*(M/h):=by
      calc M=(h:ℝ)*(M/h):=by field_simp [hp'.ne']
           _≤_:=mul_le_mul_of_nonneg_right (by linarith only [castH,Nat.cast_nonneg (α:=ℝ) H]) (div_nonneg m0 hp'.le)
    have wh:(H:ℝ)+h≤(H:ℝ)+k:=by linarith
    by_cases small:k≤h+l
    · have eqk:k=h+(k-h):=by omega
      have U:pref u k=pref a h+pref (fun i=>u (h+i)) (k-h):=by
        conv_lhs=>rw [eqk]
        unfold pref;rw [sum_range_add];congr 1;exact left h le_rfl
      rw [U]
      have l1:=ha h le_rfl
      have l2:=middle (k-h) (by omega)
      apply (abs_add_le ..).trans
      apply (add_le_add (l1.trans (mul_le_mul_of_nonneg_right wh a0)) (l2.trans midprice)).trans
      nlinarith only [mul_nonneg (show 0≤(H:ℝ)+k by positivity) (show 0≤A+2*B by positivity)]
    · have U:pref u k=pref a h+pref (fun i=>u (h+i)) l+pref (fun i=>u (h+l+i)) (k-(h+l)):=by
        conv_lhs=>rw [show k=h+l+(k-(h+l)) by omega]
        unfold pref;rw [sum_range_add,sum_range_add];congr 2;exact left h le_rfl
      rw [U,rightU _ (by omega)]
      have l1:=ha h le_rfl
      have l2:=middle l le_rfl
      have l3:=right (k-(h+l)) (by omega)
      have E : abs (pref a h+pref (fun i=>u (h+i)) l+pref (fun i=>b (h-1-i)) (k-(h+l))) ≤
          abs (pref a h)+abs (pref (fun i=>u (h+i)) l)+abs (pref (fun i=>b (h-1-i)) (k-(h+l))) :=
        (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
      apply (E.trans (add_le_add (add_le_add l1 l2) l3)).trans
      nlinarith only [mul_le_mul_of_nonneg_right wh a0,mul_le_mul_of_nonneg_right wh b0,midprice,
        mul_nonneg (show 0≤(H:ℝ)+k by positivity) a0]

#print axioms whole_drift_prefix_control
end KiwiLean.R033
