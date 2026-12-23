import KiwiLean.S0007.BestCutCells
import KiwiLean.S0007.NearCoreForcing
import KiwiLean.S0007.MaximizerTwoCorePath
import KiwiLean.S0007.StabilityConditions
import Mathlib.Analysis.Real.Sqrt

/-! Uniform inverse estimates with an arbitrarily slow vanishing relative
objective deficit. Unlike the exact-maximizer cutoff, the allowed loss is
`r² n³` and need not be of order `n²`. -/
namespace KiwiLean.S0007
noncomputable section
open Finset

/-- Best cut at relative loss r². The coefficients are uniform for every
admissible graph order and every `r≤1/1000`. -/
theorem near_optimal_quotient_cut {E : Type*} (F : Finset E) (u : E→ℝ) {r n s K : ℝ}
    (hr : 0<r) (hrs : r≤1/1000) (hn : 0<n) (hs : 0≤s) (hsn : s≤n)
    (tlo : n-s-r^2*n≤F.card) (thi : (F.card:ℝ)≤n-s+r^2*n)
    (uB : ∀ e∈F,u e≤s^2/8) (lo : n^3/54-r^2*n^3≤K)
    (hi : K≤(∑ e∈F,u e)+5*r^2*n^3) :
    |s-2*n/3|≤13*r*n ∧ (F.card:ℝ)*(s^2/8)≤n^3/54+r^2*n^3/8 ∧
      ∃ e∈F,s^2/8-u e≤28*r^2*n^2 := by
  let t : ℝ := F.card
  let B := s^2/8
  let Z := ∑ e∈F,u e
  change K≤Z+5*r^2*n^3 at hi
  have su : Z≤t*B := by simpa [Z,t,B] using sum_le_sum (fun e he ↦ uB e he)
  have tmax : t*B≤(n-s)*B+r^2*n^3/8 := by
    have H := mul_le_mul_of_nonneg_right thi (sq_nonneg s)
    have G := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsn 2) (show 0≤r^2*n by positivity)
    change t*s^2≤_ at H;dsimp only [B];nlinarith only [H,G]
  have shape : n^3/54-(n-s)*B=(3*s-2*n)^2*(3*s+n)/216 := by dsimp [B];ring
  have snon : 0≤n^3/54-(n-s)*B := by rw [shape];positivity
  have gap : n^3/54-(n-s)*B≤7*r^2*n^3 := by linarith only [lo,hi,su,tmax,show 0≤r^2*n^3 by positivity]
  have edge : t*B-Z≤7*r^2*n^3 := by linarith only [lo,hi,tmax,snon,show 0≤r^2*n^3 by positivity]
  have raw : (3*s-2*n)^2*n≤1512*r^2*n^3 := by
    nlinarith only [gap,shape,mul_nonneg (sq_nonneg (3*s-2*n)) (show 0≤3*s by positivity)]
  have sq : (s-2*n/3)^2≤168*r^2*n^2 := by
    apply (mul_le_mul_iff_left₀ hn).mp;nlinarith only [raw]
  have sz : |s-2*n/3|≤13*r*n := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp;rw [sq_abs]
    nlinarith only [sq,show 0≤r^2*n^2 by positivity]
  have rn := mul_le_mul_of_nonneg_right hrs hn.le
  have r2n := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrs 2) hn.le
  have tlarge : n/4≤t := by change n-s-r^2*n≤t at tlo;linarith only [tlo,(abs_le.mp sz).2,rn,r2n,hn]
  have tp : 0<t := by linarith only [tlarge,hn]
  have Fp : F.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ)<F.card from tp))
  obtain ⟨e,he,hgap⟩ := near_saturating_tree_edge F Fp u B (7*r^2*n^3) edge
  have eg : 7*r^2*n^3/t≤28*r^2*n^2 := by
    apply (div_le_iff₀ tp).mpr
    have H := mul_le_mul_of_nonneg_right tlarge (show 0≤28*r^2*n^2 by positivity)
    nlinarith only [H]
  have htar : t*B≤n^3/54+r^2*n^3/8 := by linarith only [tmax,snon]
  exact ⟨sz,htar,e,he,hgap.trans eg⟩

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

structure StableCutPair (r n : ℝ) (a W : Q→ℝ) (M : ℝ) (L : Finset Q) (α β : Q) : Prop where
  mem_left : α∈L
  mem_right : β∈Lᶜ
  distinct : α≠β
  left_large : n/5≤a α
  right_large : n/5≤a β
  left_near : |a α-n/3|≤15*r*n
  right_near : |a β-n/3|≤15*r*n
  left_missing : (a α)^2-W α≤224*r^2*n^2
  right_missing : (a β)^2-W β≤224*r^2*n^2
  rem_nonneg : 0≤cellRemainder a α β
  rem_le : cellRemainder a α β≤896*r^2*n
  rem_mass : weightMass W-W α-W β≤(cellRemainder a α β)^2
  cross_le : W α*W β/M≤(∑ i,a i)^2/8
  budget_lo : n^2/32≤(∑ i,a i)^2/8

private lemma asymptotic_side_defects {r n a b x A : ℝ} (hn : 0<n) (hap : 0<a) (hbp : 0<b)
    (ha : a≤n/2) (hb : n/4≤b) (hgap : b*(a^2-x)≤112*a*r^2*n^2)
    (hdom : a*(a-A)≤a^2-x) : a^2-x≤224*r^2*n^2 ∧ a-A≤448*r^2*n := by
  have hratio : 112*a≤224*b := by linarith only [ha,hb]
  have cap := mul_le_mul_of_nonneg_right hratio (show 0≤r^2*n^2 by positivity)
  have hmult := mul_le_mul_of_nonneg_left hdom hbp.le
  have loss : b*(a-A)≤112*r^2*n^2 := by
    apply (mul_le_mul_iff_right₀ hap).mp;nlinarith only [hmult,hgap]
  constructor
  · apply (mul_le_mul_iff_right₀ hbp).mp;nlinarith only [hgap,cap]
  · apply (mul_le_mul_iff_right₀ hbp).mp
    nlinarith only [loss,mul_le_mul_of_nonneg_right hb (show 0≤448*r^2*n by positivity)]

theorem stable_cells_of_cut_gap (a W : Q→ℝ) {r n M : ℝ} (L : Finset Q)
    (hr : 0<r) (hrs : r≤1/1000) (hn : 0<n) (ha : ∀ i,0≤a i) (hw : ∀ i,0≤W i)
    (hsq : ∀ i,W i≤(a i)^2) (hM : 0<M) (htot : weightMass W≤M)
    (hs : |(∑ i,a i)-2*n/3|≤13*r*n)
    (hgap : (∑ i,a i)^2/8-massOn W L*massOn W Lᶜ/M≤28*r^2*n^2) :
    ∃ α β,StableCutPair r n a W M L α β := by
  classical
  let A := ∑ i∈L,a i
  let B := ∑ i∈Lᶜ,a i
  let x := ∑ i∈L,W i
  let y := ∑ i∈Lᶜ,W i
  let g := (A+B)^2/8-x*y/M
  have ab : A+B=∑ i,a i := Finset.sum_add_sum_compl L a
  have xy : x+y=weightMass W := Finset.sum_add_sum_compl L W
  have sqmass (S : Finset Q) : (∑ i∈S,W i)≤(∑ i∈S,a i)^2 :=
    (Finset.sum_le_sum fun i _ ↦ hsq i).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ ha i)
  have Ap : 0≤A := sum_nonneg fun i _ ↦ ha i
  have Bp : 0≤B := sum_nonneg fun i _ ↦ ha i
  have xp : 0≤x := sum_nonneg fun i _ ↦ hw i
  have yp : 0≤y := sum_nonneg fun i _ ↦ hw i
  have ine := inverse_cut_budget Ap Bp xp yp (sqmass L) (sqmass Lᶜ) hM (xy.le.trans htot)
  change (A-B)^2≤8*g ∧ B*(A^2-x)≤4*A*g ∧ A*(B^2-y)≤4*B*g at ine
  have gap : g≤28*r^2*n^2 := by dsimp only [g];rw [ab];simpa only [massOn_sum] using hgap
  have sep : |A-B|≤15*r*n := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp;rw [sq_abs]
    nlinarith only [ine.1,gap,show 0≤r^2*n^2 by positivity]
  rw [←ab] at hs
  have rn := mul_le_mul_of_nonneg_right hrs hn.le
  have r2 : r^2*n≤r*n/1000 := by
    have H := mul_le_mul_of_nonneg_right hrs (show 0≤r*n by positivity);nlinarith only [H]
  have nearA : |A-n/3|≤14*r*n := by
    rw [abs_le];constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp sep).1,(abs_le.mp sep).2]
  have nearB : |B-n/3|≤14*r*n := by
    rw [abs_le];constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp sep).1,(abs_le.mp sep).2]
  have al : n/4≤A := by linarith only [(abs_le.mp nearA).1,rn,hn]
  have bl : n/4≤B := by linarith only [(abs_le.mp nearB).1,rn,hn]
  have au : A≤n/2 := by linarith only [(abs_le.mp nearA).2,rn,hn]
  have bu : B≤n/2 := by linarith only [(abs_le.mp nearB).2,rn,hn]
  have aP : 0<A := by linarith only [al,hn]
  have bP : 0<B := by linarith only [bl,hn]
  have nonempty (S : Finset Q) (h : 0<∑ i∈S,a i) : S.Nonempty := by by_contra! h';rw [h'] at h;simp at h
  obtain ⟨α,hα,hα₁,hα₂,hα₃⟩ := dominant_cut_cluster a W ha hsq L (nonempty _ aP)
  obtain ⟨β,hβ,hβ₁,hβ₂,hβ₃⟩ := dominant_cut_cluster a W ha hsq Lᶜ (nonempty _ bP)
  have di : α≠β := fun he ↦ (Finset.mem_compl.mp hβ) (he ▸ hα)
  have cA := mul_le_mul_of_nonneg_left gap (show 0≤4*A by positivity)
  have cB := mul_le_mul_of_nonneg_left gap (show 0≤4*B by positivity)
  obtain ⟨ax,remA⟩ := asymptotic_side_defects hn aP bP au bl
    (show B*(A^2-x)≤112*A*r^2*n^2 by nlinarith only [ine.2.1,cA]) hα₁
  obtain ⟨byy,remB⟩ := asymptotic_side_defects hn bP aP bu al
    (show A*(B^2-y)≤112*B*r^2*n^2 by nlinarith only [ine.2.2,cB]) hβ₁
  have aα : a α≤A := single_le_sum (fun i _ ↦ ha i) hα
  have aβ : a β≤B := single_le_sum (fun i _ ↦ ha i) hβ
  have X : cellRemainder a α β=(A-a α)+(B-a β) := by unfold cellRemainder;rw [←ab];ring
  have left_rem : (∑ i∈L.erase α,W i)=x-W α := by
    have z := Finset.add_sum_erase L W hα; change W α+_=x at z; linarith only [z]
  have right_rem : (∑ i∈Lᶜ.erase β,W i)=y-W β := by
    have z := Finset.add_sum_erase Lᶜ W hβ; change W β+_=y at z; linarith only [z]
  rw [left_rem] at hα₃; rw [right_rem] at hβ₃
  change x-W α≤(A-a α)^2 at hα₃
  change y-W β≤(B-a β)^2 at hβ₃
  have crossprod := mul_le_mul (show W α≤x from single_le_sum (fun i _ ↦ hw i) hα)
    (show W β≤y from single_le_sum (fun i _ ↦ hw i) hβ) (hw β) xp
  have cross : x*y/M≤(∑ i,a i)^2/8 := by
    apply (div_le_iff₀ hM).mpr
    have H := cut_budget_of_clusters a W ha hw hsq htot L
    rw [massOn_sum,massOn_sum] at H;calc _ ≤ _ := H
                                       _ = _ := by ring
  have budget : n^2/32≤(∑ i,a i)^2/8 := by
    have z := pow_le_pow_left₀ (by positivity : 0≤n/2) (show n/2≤A+B by linarith only [al,bl]) 2
    rw [←ab];nlinarith only [z]
  have la : |a α-n/3|≤15*r*n := by rw [abs_le];constructor <;> linarith only [(abs_le.mp nearA).1,(abs_le.mp nearA).2,aα,remA,r2,show 0≤r*n by positivity]
  have lb : |a β-n/3|≤15*r*n := by rw [abs_le];constructor <;> linarith only [(abs_le.mp nearB).1,(abs_le.mp nearB).2,aβ,remB,r2,show 0≤r*n by positivity]
  exact ⟨α,β,{
    mem_left := hα
    mem_right := hβ
    distinct := di
    left_large := by linarith only [(abs_le.mp la).1,rn,hn]
    right_large := by linarith only [(abs_le.mp lb).1,rn,hn]
    left_near := la
    right_near := lb
    left_missing := hα₂.trans ax
    right_missing := hβ₂.trans byy
    rem_nonneg := by rw [X]; exact add_nonneg (sub_nonneg.mpr aα) (sub_nonneg.mpr aβ)
    rem_le := by rw [X];linarith only [remA,remB]
    rem_mass := by rw [X,←xy]; nlinarith only [hα₃,hβ₃,mul_nonneg (sub_nonneg.mpr aα) (sub_nonneg.mpr aβ)]
    cross_le := (div_le_div_of_nonneg_right crossprod hM.le).trans cross
    budget_lo := budget }⟩

#print axioms near_optimal_quotient_cut
#print axioms stable_cells_of_cut_gap
end
end KiwiLean.S0007

/-! Uniform finite necessity for all rates of approach to the leading
Kemeny constant. Units are physical vertices, edges, and random-walk time. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical

private theorem asymptotic_threshold_error {q n H r : ℝ} (hq : 10^10≤q) (hn : n=q^4)
    (hH : q^2≤H) (hH' : H≤q^2+1) (hr : 1≤r^2*q^2) :
    q^2≤r^2*n ∧ 1≤r^2*n ∧ n^2*H+3*n^3/H≤5*r^2*n^3 := by
  have qp : 0<q := by linarith only [hq]
  have hp := (sq_pos_of_pos qp).trans_le hH
  have q2 : 1≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have rn : q^2≤r^2*n := by rw [hn];nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg q)]
  have ten : q^10≤r^2*n^3 := by rw [hn];nlinarith only [mul_le_mul_of_nonneg_right hr (show 0≤q^10 by positivity)]
  have low : q^8≤q^10 := by nlinarith only [mul_le_mul_of_nonneg_right q2 (show 0≤q^8 by positivity)]
  have light : n^2*H≤q^10+q^8 := by
    have H := mul_le_mul_of_nonneg_left hH' (sq_nonneg n);rw [hn] at H ⊢;nlinarith only [H]
  have diam : n^3/H≤q^10 := by
    apply (div_le_iff₀ hp).mpr; rw [hn]
    nlinarith only [mul_le_mul_of_nonneg_right hH (show 0≤q^10 by positivity)]
  refine ⟨rn,q2.trans rn,?_⟩
  rw [show 3*n^3/H=3*(n^3/H) by ring]; linarith only [light,diam,low,ten]

private theorem asymptotic_corridor_bounds {r n H s t A B D X O m M cap K : ℝ}
    (hr : 0<r) (hrs : r≤1/1000) (hn : 0<n) (hH : 0<H) (hone : 1≤r^2*n)
    (err : n^2*H+3*n^3/H≤5*r^2*n^3) (tlo : n-s-r^2*n≤t) (hs : s≤n)
    (snear : |s-2*n/3|≤13*r*n) (hB : n^2/32≤s^2/8)
    (tB : t*(s^2/8)≤n^3/54+r^2*n^3/8) (ma : 0≤M) (MB : M≤n^2)
    (x0 : 0≤X) (xU : X≤896*r^2*n) (xS : A+B+X=s) (mU : m≤X^2)
    (cp : cap≤s^2/8) (dp : 0≤D) (o0 : 0≤O) (cnt : O+A+B+(D-1)=n)
    (na : |A-n/3|≤15*r*n) (nb : |B-n/3|≤15*r*n)
    (lo : n^3/54-r^2*n^3≤K) (hi : K≤D*cap+(6*A/H+6*B/H)*M/2+n*(n*H+m)) :
    |D-n/3|≤32*r*n ∧ O≤1154*r^2*n := by
  have rr : r^2*n≤r*n/1000 := by
    nlinarith only [mul_le_mul_of_nonneg_right hrs (show 0≤r*n by positivity)]
  have xu' : X≤r*n := by linarith only [xU,rr,show 0≤r*n by positivity]
  have disc : n*m≤r^2*n^3 := by
    have H := mul_le_mul_of_nonneg_left (mU.trans (pow_le_pow_left₀ x0 xu' 2)) hn.le
    nlinarith only [H]
  have ab := mul_le_mul (show A+B≤n by linarith only [hs,xS,x0]) MB ma hn.le
  have diam : (6*A/H+6*B/H)*M/2≤3*n^3/H := by
    rw [show (6*A/H+6*B/H)*M/2=3*((A+B)*M)/H by ring]
    apply (div_le_div_iff_of_pos_right hH).mpr;nlinarith only [ab]
  have dc := mul_le_mul_of_nonneg_left cp dp
  have cmp : (t-D)*(s^2/8)≤8*r^2*n^3 := by
    nlinarith only [lo,hi,err,tB,disc,diam,dc,show 0≤r^2*n^3 by positivity]
  have td : t-D≤256*r^2*n := by
    by_contra! h
    have Bp : 0<s^2/8 := (show 0<n^2/32 by positivity).trans_le hB
    have f := mul_lt_mul_of_pos_right h Bp
    have g := mul_le_mul_of_nonneg_left hB (show 0≤256*r^2*n by positivity)
    nlinarith only [cmp,f,g]
  constructor
  · rw [abs_le];constructor
    · linarith only [td,tlo,(abs_le.mp snear).2,rr,show 0≤r*n by positivity]
    · linarith only [cnt,o0,(abs_le.mp na).1,(abs_le.mp nb).1,hone,rr,show 0≤r*n by positivity]
  · linarith only [td,tlo,xU,cnt,xS,hone]

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- The selected sets and shortest path for an arbitrary near-optimal
connected graph. The bounds also cover ordered missing slots, including
the diagonal, and hence exclude hidden large induced-clique defects. -/
theorem near_optimal_graph_has_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x₀ : V) {q r : ℝ} {h : ℕ} (hq : 10^10≤q)
    (hn : (Fintype.card V:ℝ)=q^4) (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1)
    (hr : 0<r) (hrs : r≤1/1000) (scale : 1≤r^2*q^2)
    (lower : (Fintype.card V:ℝ)^3/54-r^2*(Fintype.card V:ℝ)^3≤randomTarget (ofGraph G hc) x₀) :
    let n : ℝ := Fintype.card V
    ∃ (A B : Finset V) (u v : V) (p : G.Walk u v), Disjoint A B ∧ u∈A ∧ v∈B ∧
      p.length=G.dist u v ∧ (∀ i∈A,∀ j∈B,p.length≤G.dist i j) ∧
      |(A.card:ℝ)-n/3|≤15*r*n ∧ |(B.card:ℝ)-n/3|≤15*r*n ∧
      |(p.length:ℝ)-n/3|≤32*r*n ∧
      ((∑ i∈A,(absent G A i).card:ℕ):ℝ)≤224*r^2*n^2 ∧
      ((∑ i∈B,(absent G B i).card:ℕ):ℝ)≤224*r^2*n^2 ∧
      (((A∪B)∪corridorInterior p)ᶜ.card:ℝ)≤1154*r^2*n := by
  classical
  let n : ℝ := Fintype.card V
  let H : ℝ := h
  let a := activeCellSizes G h
  let W := heavyCellWeights G h
  let M := volume (ofGraph G hc)
  let s := ∑ i,a i
  let k := ∑ i : (heavyGraph G h).ConnectedComponent,(activeFlag G h i:ℝ)
  have qp : 0<q := by linarith only [hq]
  have np : 0<n := by rw [show n=q^4 from hn];positivity
  have hp : (0:ℝ)<h := (sq_pos_of_pos qp).trans_le hH
  have hpos : 0<h := by exact_mod_cast hp
  obtain ⟨T,dec,rest⟩ := actual_tree_cut_witness G hc x₀ h hpos
  let : DecidableRel T.Adj := dec
  obtain ⟨tree,hct,hs,hsn,hk,hks,hM,hMM,hall,hTot,_,hu,hupper⟩ := rest
  let f := clusterMap G h
  let u := fun e ↦ massOn W (rootSide T (f x₀) e)*massOn W (rootSide T (f x₀) e)ᶜ/M
  have kbd : k≤q^2 := by
    change H*k≤s at hks;change s≤n at hsn;change 0≤k at hk
    have z := (mul_le_mul_of_nonneg_right hH hk).trans (hks.trans hsn)
    rw [show n=q^4 from hn] at z;apply (mul_le_mul_iff_right₀ (sq_pos_of_pos qp)).mp;nlinarith only [z]
  obtain ⟨rn,one,err⟩ := asymptotic_threshold_error hq hn hH hH' scale
  let t : ℝ := T.edgeFinset.card
  change t+1=n-s+k at hct;change 0≤k at hk
  change q^2≤r^2*n at rn;change 1≤r^2*n at one
  have tlo : n-s-r^2*n≤t := by linarith only [hct,hk,one]
  have thi : t≤n-s+r^2*n := by linarith only [hct,kbd,rn]
  change randomTarget (ofGraph G hc) x₀≤(∑ e∈T.edgeFinset,u e)+n^2*H+3*n^3/H at hupper
  change n^2*H+3*n^3/H≤5*r^2*n^3 at err
  have hsum : randomTarget (ofGraph G hc) x₀≤(∑ e∈T.edgeFinset,u e)+5*r^2*n^3 := by linarith only [hupper,err]
  obtain ⟨snear,tB,e,_,egap⟩ := near_optimal_quotient_cut T.edgeFinset u hr hrs np hs hsn
    tlo thi (fun e he ↦ (hu e he).2) lower hsum
  obtain ⟨α,β,pair⟩ := stable_cells_of_cut_gap a W (rootSide T (f x₀) e) hr hrs np
    (fun i ↦ (hall i).1) (fun i ↦ (hall i).2.1) (fun i ↦ (hall i).2.2) hM hTot snear egap
  let A := clusterFiber G h α
  let B := clusterFiber G h β
  have phys (i) (hi : n/5≤a i) : ((clusterFiber G h i).card:ℝ)=a i := by
    have pa : 0<a i := by linarith only [hi,np]
    by_cases act : clusterActive G h i
    · simp [a,activeCellSizes,activeSize,act]
    · simp [a,activeCellSizes,activeSize,act] at pa
  have ca : (A.card:ℝ)=a α := phys α pair.left_large
  have cb : (B.card:ℝ)=a β := phys β pair.right_large
  have ma : ((∑ i∈A,(absent G A i).card:ℕ):ℝ)≤224*r^2*n^2 := by
    have z := square_defect_covers_missing_slots G h α
    change _≤(A.card:ℝ)^2-W α at z;rw [ca] at z;exact z.trans pair.left_missing
  have mb : ((∑ i∈B,(absent G B i).card:ℕ):ℝ)≤224*r^2*n^2 := by
    have z := square_defect_covers_missing_slots G h β
    change _≤(B.card:ℝ)^2-W β at z;rw [cb] at z;exact z.trans pair.right_missing
  obtain ⟨u0,hu0,v0,hv0,p,hp',hmin,cnt,up,rst⟩ := two_heavy_cells_geodesic G hc h hpos α β pair.distinct x₀
  let O := ((A∪B)∪corridorInterior p)ᶜ
  let X := cellRemainder a α β
  have distinct : u0≠v0 := by
    rintro rfl;exact pair.distinct (((mem_clusterFiber G h).mp hu0).symm.trans ((mem_clusterFiber G h).mp hv0))
  have dp : 0<p.length := hp' ▸ hc.pos_dist_of_ne distinct
  have ncnt : O.card+A.card+B.card+(p.length-1)=Fintype.card V := cnt
  have rc : (O.card:ℝ)+A.card+B.card+((p.length:ℝ)-1)=n := by
    have z := congrArg (fun t : ℕ ↦ (t:ℝ)) ncnt
    simpa only [Nat.cast_add,Nat.cast_sub (show 1≤p.length from dp),Nat.cast_one] using z
  have size : a α+a β+X=s := by dsimp only [s,X,cellRemainder];ring
  rw [ca,cb] at rc
  obtain ⟨dd,oo⟩ := asymptotic_corridor_bounds hr hrs np hp one err tlo hsn snear pair.budget_lo
    tB hM.le hMM pair.rem_nonneg pair.rem_le size pair.rem_mass pair.cross_le
    (Nat.cast_nonneg p.length) (Nat.cast_nonneg O.card) rc pair.left_near pair.right_near lower up
  have dis := (actual_corridor_partition A B p hu0 hv0 hmin dp).1
  refine ⟨A,B,u0,v0,p,dis,hu0,hv0,hp',hmin,?_,?_,dd,ma,mb,oo⟩
  · rw [ca];exact pair.left_near
  · rw [cb];exact pair.right_near

#print axioms near_optimal_graph_has_path
end
end KiwiLean.S0007

/-! Necessity in the full asymptotic stability equivalence. There is no
rate hypothesis on the objective deficit. One actual choice of sets and
attained set-distance is made simultaneously for the whole graph family. -/
namespace KiwiLean.S0007
noncomputable section
open Filter Finset Electrical
open scoped Classical Topology
universe u

private theorem limit_size_from_error (b n r : ℕ→ℝ) (C : ℝ)
    (rp : Tendsto r atTop (𝓝 0)) (np : ∀ᶠ i in atTop,0<n i)
    (err : ∀ᶠ i in atTop,|b i-n i/3|≤C*r i*n i) :
    Tendsto (fun i ↦ b i/n i) atTop (𝓝 (1/3:ℝ)) := by
  have rz : Tendsto (fun i ↦ C*r i) atTop (𝓝 0) := by simpa using rp.const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) _ rz
  filter_upwards [np,err] with i hi he
  rw [show b i/n i-1/3=(b i-n i/3)/n i by field_simp [hi.ne'],abs_div,abs_of_pos hi]
  exact (div_le_iff₀ hi).mpr he

private theorem limit_missing_from_error (b n r : ℕ→ℝ) (C : ℝ)
    (rp : Tendsto r atTop (𝓝 0)) (np : ∀ᶠ i in atTop,0<n i) (bp : ∀i,0≤b i)
    (err : ∀ᶠ i in atTop,b i≤C*r i^2*n i^2) :
    Tendsto (fun i ↦ b i/n i^2) atTop (𝓝 0) := by
  have rz : Tendsto (fun i ↦ C*(r i)^2) atTop (𝓝 0) := by simpa using (rp.pow 2).const_mul C
  apply squeeze_zero' (.of_forall fun i ↦ div_nonneg (bp i) (sq_nonneg _)) _ rz
  filter_upwards [np,err] with i hi he
  exact (div_le_iff₀ (sq_pos_of_pos hi)).mpr he

private lemma lossSlots_eq_absent {U : Type*} (G : SimpleGraph U) [DecidableRel G.Adj] (C : Finset U) :
    lostSlots G C=∑ i∈C,(absent G C i).card := by
  unfold lostSlots absent
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter]

private structure RateGeometry {V : Type u} [Fintype V] (G : SimpleGraph V)
    (r : ℝ) (T : Finset V × Finset V × ℕ) : Prop where
  dis : Disjoint T.1 T.2.1
  dist : IsSetDistance G T.1 T.2.1 T.2.2
  a : |(T.1.card:ℝ)-(Fintype.card V:ℝ)/3|≤15*r*(Fintype.card V)
  b : |(T.2.1.card:ℝ)-(Fintype.card V:ℝ)/3|≤15*r*(Fintype.card V)
  d : |(T.2.2:ℝ)-(Fintype.card V:ℝ)/3|≤32*r*(Fintype.card V)
  ma : (lostSlots G T.1:ℝ)≤224*r^2*(Fintype.card V:ℝ)^2
  mb : (lostSlots G T.2.1:ℝ)≤224*r^2*(Fintype.card V:ℝ)^2

/-- Sharp near-maximal Kemeny value implies the literal structural
condition for any sequence of connected simple graphs. No prescribed
rate of convergence of either the order or the normalized objective. -/
theorem stability_necessity {V : ℕ→Type u} [∀i,Fintype (V i)] [∀i,DecidableEq (V i)]
    [∀i,Nontrivial (V i)] (G : (i : ℕ)→SimpleGraph (V i)) [∀i,DecidableRel (G i).Adj]
    (hc : ∀i,(G i).Connected) (start : ∀i,V i)
    (orderInf : Tendsto (fun i ↦ Fintype.card (V i)) atTop atTop)
    (hK : Tendsto (fun i ↦ randomTarget (ofGraph (G i) (hc i)) (start i)/(Fintype.card (V i):ℝ)^3)
      atTop (𝓝 (1/54:ℝ))) : Nonempty (NearCliquePair G) := by
  classical
  let n (i : ℕ) : ℝ := Fintype.card (V i)
  let K (i : ℕ) := randomTarget (ofGraph (G i) (hc i)) (start i)
  let loss (i : ℕ) := |K i/(n i)^3-1/54|
  let r (i : ℕ) := Real.sqrt (loss i+(Real.sqrt (n i))⁻¹)
  have normK : Tendsto (fun i ↦ K i/n i^3) atTop (𝓝 (1/54:ℝ)) := hK
  have ninf : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp orderInf
  have linv : Tendsto (fun i ↦ (Real.sqrt (n i))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ninf)
  have lzero : Tendsto loss atTop (𝓝 0) := by
    simpa only [loss,sub_self,abs_zero] using (normK.sub_const (1/54:ℝ)).abs
  have rzero : Tendsto r atTop (𝓝 0) := by
    have H := (Real.continuous_sqrt.tendsto 0).comp (show Tendsto (fun i ↦ loss i+(Real.sqrt (n i))⁻¹) atTop (𝓝 0) by simpa using lzero.add linv)
    simpa only [r,Function.comp_def,Real.sqrt_zero] using H
  have nLarge : ∀ᶠ i in atTop,10^40≤n i := ninf.eventually_ge_atTop _
  have nPos : ∀ᶠ i in atTop,0<n i := nLarge.mono fun _ h ↦ (by norm_num : (0:ℝ)<10^40).trans_le h
  have rs : ∀ᶠ i in atTop,r i<1/1000 := rzero.eventually_lt_const (by norm_num)
  have good : ∀ᶠ i in atTop,∃ C : Finset (V i) × Finset (V i) × ℕ,RateGeometry (G i) (r i) C := by
    filter_upwards [nLarge,nPos,rs] with i large pos ri
    let z := Real.sqrt (n i)
    let q := Real.sqrt z
    let h := ⌈z⌉₊
    have zp : 0<z := Real.sqrt_pos.mpr pos
    have q2 : q^2=z := Real.sq_sqrt zp.le
    have rpos : 0<r i := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (abs_nonneg _) (inv_pos.mpr zp))
    have r2 : r i^2=loss i+z⁻¹ := Real.sq_sqrt (add_nonneg (abs_nonneg _) (inv_nonneg.mpr zp.le))
    have enough : 1≤r i^2*q^2 := by
      rw [q2,r2,add_mul,inv_mul_cancel₀ zp.ne'];linarith only [mul_nonneg (show 0≤loss i from abs_nonneg _) zp.le]
    have enoughK : 1/54-r i^2≤K i/n i^3 := by
      rw [r2];dsimp only [loss];linarith only [neg_abs_le (K i/n i^3-1/54),inv_nonneg.mpr zp.le]
    have lower : n i^3/54-r i^2*n i^3≤K i := by
      have H := (le_div_iff₀ (show 0<n i^3 by positivity)).mp enoughK
      nlinarith only [H]
    obtain ⟨hq,hN,hH,hH',_⟩ := canonical_kemeny_scale large
    obtain ⟨A,B,a,b,w,dis,ha,hb,hp,hm,hA,hB,hD,ma,mb,_⟩ :=
      near_optimal_graph_has_path (G i) (hc i) (start i) (q:=q) (h:=h) hq hN hH hH' rpos ri.le enough lower
    exact ⟨(A,B,w.length),{
      dis := dis
      dist := ⟨⟨a,ha,b,hb,hp⟩,hm⟩
      a := hA
      b := hB
      d := hD
      ma := by change (lostSlots (G i) A:ℝ)≤_; rw [lossSlots_eq_absent]; exact ma
      mb := by change (lostSlots (G i) B:ℝ)≤_; rw [lossSlots_eq_absent]; exact mb }⟩
  let T (i : ℕ) : Finset (V i) × Finset (V i) × ℕ :=
    if H : ∃ t,RateGeometry (G i) (r i) t then Classical.choose H else (∅,∅,0)
  have spec : ∀ᶠ i in atTop,RateGeometry (G i) (r i) (T i) := by
    filter_upwards [good] with i hi;simpa only [T,dite_eq_left hi] using Classical.choose_spec hi
  exact ⟨{
    left := fun i ↦ (T i).1
    right := fun i ↦ (T i).2.1
    sep := fun i ↦ (T i).2.2
    geometry := spec.mono fun _ h ↦ ⟨h.dis,h.dist⟩
    leftSize := limit_size_from_error _ n r 15 rzero nPos (spec.mono fun _ h ↦ h.a)
    rightSize := limit_size_from_error _ n r 15 rzero nPos (spec.mono fun _ h ↦ h.b)
    distance := limit_size_from_error _ n r 32 rzero nPos (spec.mono fun _ h ↦ h.d)
    leftMissing := limit_missing_from_error _ n r 224 rzero nPos (fun _ ↦ Nat.cast_nonneg _) (spec.mono fun _ h ↦ h.ma)
    rightMissing := limit_missing_from_error _ n r 224 rzero nPos (fun _ ↦ Nat.cast_nonneg _) (spec.mono fun _ h ↦ h.mb) }⟩

#print axioms stability_necessity
end
end KiwiLean.S0007

