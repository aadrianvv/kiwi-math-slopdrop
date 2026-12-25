import KiwiLean.R007.ExactMeshPointwise
/-! An actual fixed real grid covers the *moving* interval of two
Durfee sides in both directions. Lower and upper endpoints need
only converge, not land on the sample grid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory Filter Real Finset Set
def clampTo (a b t:ℝ):ℝ:=max a (min b t)
theorem clamp_mem {a b:ℝ}(ab:a≤b)(t:ℝ):clampTo a b t∈Icc a b:=
  ⟨le_max_left _ _,max_le ab (min_le_left _ _)⟩
theorem moving_clamp {a b c d t r:ℝ}(ab:a≤b)(ct:c≤t)(td:t≤d)
    (ca:|c-a|≤r)(db:|d-b|≤r):|t-clampTo a b t|≤r:=by
  by_cases lo:t<a
  · have H:clampTo a b t=a:=max_eq_left ((min_le_right b t).trans lo.le)
    rw [H,abs_of_neg (sub_neg.mpr lo)];linarith only[ct,(abs_le.mp ca).1]
  by_cases hi:b<t
  · have H:clampTo a b t=b:=by rw [clampTo,min_eq_left hi.le,max_eq_right ab]
    rw [H,abs_of_nonneg (sub_nonneg.mpr hi.le)];linarith only[td,(abs_le.mp db).2]
  rw[clampTo,min_eq_right (le_of_not_gt hi),max_eq_right (le_of_not_gt lo),sub_self,abs_zero]
  exact (abs_nonneg _).trans ca

def uniformKnot (a b:ℝ)(G:ℕ)(j:Fin (G+1)):ℝ:=a+(b-a)*j.val/G
theorem uniform_grid_mem {a b:ℝ}(ab:a≤b){G:ℕ}(gp:0<G)(i:Fin (G+1)):
    uniformKnot a b G i∈Icc a b:=by
  have P:(0:ℝ)<G:=Nat.cast_pos.mpr gp
  have I:(i.val:ℝ)≤G:=by exact_mod_cast (show i.val≤G from Nat.lt_succ_iff.mp i.isLt)
  unfold uniformKnot
  have lo:0≤(b-a)*i.val/G:=div_nonneg (mul_nonneg (sub_nonneg.mpr ab) (Nat.cast_nonneg _)) P.le
  have hi:(b-a)*i.val/G≤b-a:=(div_le_iff₀ P).mpr (mul_le_mul_of_nonneg_left I (sub_nonneg.mpr ab))
  exact ⟨by linarith only[lo],by linarith only[hi]⟩
theorem actual_uniform_net {a b:ℝ}(ab:a<b){G:ℕ}(gp:0<G){t:ℝ}(u:t∈Icc a b):
    ∃i:Fin (G+1),|t-uniformKnot a b G i|≤(b-a)/G:=by
  have D:0<b-a:=sub_pos.mpr ab
  have P:(0:ℝ)<G:=Nat.cast_pos.mpr gp
  let v:=(t-a)*G/(b-a)
  have vn:0≤v:=div_nonneg (mul_nonneg (sub_nonneg.mpr u.1) P.le) D.le
  have vG:v≤G:=by apply (div_le_iff₀ D).mpr;nlinarith only[mul_le_mul_of_nonneg_right u.2 P.le]
  let k:=⌊v⌋₊
  have kv:(k:ℝ)≤v:=Nat.floor_le vn
  have vk:v<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have K:k≤G:=by exact_mod_cast kv.trans vG
  refine ⟨⟨k,by omega⟩,?_⟩
  have eq:v*(b-a)=(t-a)*G:=by dsimp only[v];field_simp[D.ne']
  have lo:=mul_le_mul_of_nonneg_right kv D.le
  have hi:=mul_le_mul_of_nonneg_right vk.le D.le
  change |t-(a+(b-a)*k/G)|≤(b-a)/G
  have A:0≤t-(a+(b-a)*k/G):=by
    have H:(b-a)*k/G≤t-a:=(div_le_iff₀ P).mpr (by nlinarith only[lo,eq])
    linarith only[H]
  rw[abs_of_nonneg A,le_div_iff₀ P]
  calc _ = (t-a)*G-(b-a)*k:=by field_simp[P.ne'];ring
       _ ≤ b-a:=by nlinarith only[hi,eq]

theorem finite_net_covers_moving {I:Type*}{M a b h σ:ℝ}(mp:0<M)(ap:0≤a)(ab:a≤b)(hp:0≤h)
    {L H J m:ℕ}(span:L+1≤H)(hj:H≤J)(last:⌊M*b⌋₊+1≤J)
    (lo:|((L+1:ℕ):ℝ)/M-a|≤σ)(hi:|(H:ℝ)/M-b|≤σ)(t:I→ℝ)
    (membership:∀j,t j∈Icc a b)(net:∀u∈Icc a b,∃j,|u-t j|≤h)
    (budget:M*(h+σ+1/M)+1≤(m:ℝ)):CutMesh M (h+σ+1/M) L H J m t:=by
  let A:=((L+1:ℕ):ℝ)/M;let B:=(H:ℝ)/M;let r:=h+σ+1/M
  have nP:0≤1/M:=one_div_nonneg.mpr mp.le
  have AB:A≤B:=div_le_div_of_nonneg_right (by exact_mod_cast span) mp.le
  have Aa:|A-a|≤σ:=lo;have Bb:|B-b|≤σ:=hi
  have absrel (j:I)(k:ℕ)(D:|t j-k/M|≤r):|M*t j-k|+1≤(m:ℝ):=by
    have E:M*t j-k=M*(t j-k/M):=by field_simp [mp.ne']
    rw[E,abs_mul,abs_of_pos mp];exact (add_le_add (mul_le_mul_of_nonneg_left D mp.le) (le_rfl: (1:ℝ)≤1)).trans budget
  refine ⟨hj,?_,?_,?_⟩
  · intro j;exact ⟨mul_nonneg mp.le (ap.trans (membership j).1),(Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left (membership j).2 mp.le)) 1).trans last⟩
  · intro k kL kH
    let x:=(k:ℝ)/M
    have xA:A≤x:=div_le_div_of_nonneg_right (by exact_mod_cast (show L+1≤k by omega)) mp.le
    have xB:x≤B:=div_le_div_of_nonneg_right (by exact_mod_cast kH) mp.le
    have d:=moving_clamp ab xA xB Aa Bb
    obtain ⟨j,s⟩:=net (clampTo a b x) (clamp_mem ab x)
    have D:|t j-k/M|≤r:=by
      rw[abs_sub_comm];exact (abs_sub_le x (clampTo a b x) (t j)).trans (by dsimp only[r];linarith only[d,s,nP])
    exact ⟨j,absrel j k D,D⟩
  · intro j
    let x:=clampTo A B (t j)
    have xm:x∈Icc A B:=clamp_mem AB (t j)
    have D:|t j-x|≤σ:=moving_clamp AB (membership j).1 (membership j).2 (by simpa only[abs_sub_comm a A] using Aa) (by simpa only[abs_sub_comm b B] using Bb)
    have mA:((L+1:ℕ):ℝ)≤M*x:=by
      have u:((L+1:ℕ):ℝ)≤x*M:=(div_le_iff₀ mp).mp xm.1
      simpa only[mul_comm x M] using u
    have mB:M*x≤(H:ℝ):=by
      have u:x*M≤(H:ℝ):=(le_div_iff₀ mp).mp xm.2
      simpa only[mul_comm x M] using u
    let k:=⌊M*x⌋₊
    have kL:L+1≤k:=Nat.le_floor mA
    have kx:(k:ℝ)≤M*x:=Nat.floor_le ((Nat.cast_nonneg _).trans mA)
    have kH:k≤H:=by exact_mod_cast kx.trans mB
    have floor:M*x<(k:ℝ)+1:=Nat.lt_floor_add_one _
    have dx:|x-k/M|≤1/M:=by
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ mp).mpr (by simpa only[mul_comm x M] using kx))),le_div_iff₀ mp]
      calc _=M*x-k:=by field_simp [mp.ne']
           _≤1:=by linarith only[floor]
    have close:|t j-k/M|≤r:=(abs_sub_le (t j) x (k/M)).trans (by dsimp only[r];linarith only[D,dx,hp])
    exact ⟨k,by omega,kH,absrel j k close,close⟩
#print axioms actual_uniform_net
#print axioms finite_net_covers_moving
end KiwiLean.R007.BlockFourier.MacroBridge

