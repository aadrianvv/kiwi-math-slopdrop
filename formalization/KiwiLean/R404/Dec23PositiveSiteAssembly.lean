import KiwiLean.R404.Dec23MiddleGatePrices
import KiwiLean.R404.Dec23GlobalPivotSummation
/-! Genuine finite-site Russo sums on every annulus, including both walls,
all bounded microscopic sites, and the actual positive changes in the bulk. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Finset MeasureTheory Real Pivotal RectPivotal GPSLocal ArmScaleCost KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def maxRadial:ℝ:=max (radialBudget (5/4)) (radialBudget (3/2))
def totalSiteBudget (K B:ℝ):ℝ:=1089*(K*gateFactor)+oneGateBudget K B*wallBudget+
      oneGateBudget K B*wallBudget+bothGateBudget K B*maxRadial

theorem finite_four_zones {α:Type*}(A:Finset α) (f:α→ℝ) (P Q S:α→Prop)[DecidablePred P][DecidablePred Q][DecidablePred S]
    {a b c d:ℝ}
    (small:∀U:Finset α,U⊆A→(∀x∈U,P x)→(∑x∈U,f x)≤a)
    (inner:∀U:Finset α,U⊆A→(∀x∈U,Q x)→(∑x∈U,f x)≤b)
    (outer:∀U:Finset α,U⊆A→(∀x∈U,S x)→(∑x∈U,f x)≤c)
    (middle:∀U:Finset α,U⊆A→(∀x∈U,¬P x ∧ ¬Q x ∧ ¬S x)→(∑x∈U,f x)≤d):
    (∑x∈A,f x)≤a+b+c+d:=by
  let V:=A.filter fun x=>¬ P x
  let W:=V.filter fun x=>¬ Q x
  have va:V⊆A:=filter_subset _ _
  have wv:W⊆V:=filter_subset _ _
  have wa:=wv.trans va
  have m:=small (A.filter P) (filter_subset _ _) (fun _ hx=>(mem_filter.mp hx).2)
  have i:=inner (V.filter Q) ((filter_subset _ _).trans va) (fun _ hx=>(mem_filter.mp hx).2)
  have o:=outer (W.filter S) ((filter_subset _ _).trans wa) (fun _ hx=>(mem_filter.mp hx).2)
  have z:=middle (W.filter fun x=>¬ S x) ((filter_subset _ _).trans wa) (by
    intro x hx
    obtain ⟨hw,ns⟩:=mem_filter.mp hx
    obtain ⟨hv,nq⟩:=mem_filter.mp (show x∈W from hw)
    exact ⟨(mem_filter.mp (show x∈V from hv)).2,nq,ns⟩)
  have split0: (∑x∈A.filter P,f x)+(∑x∈V,f x)=∑x∈A,f x:=sum_filter_add_sum_filter_not A P f
  have split1: (∑x∈V.filter Q,f x)+(∑x∈W,f x)=∑x∈V,f x:=sum_filter_add_sum_filter_not V Q f
  have split2: (∑x∈W.filter S,f x)+(∑x∈W.filter (fun x=>¬ S x),f x)=∑x∈W,f x:=sum_filter_add_sum_filter_not W S f
  linarith only [m,i,o,z,split0,split1,split2]

theorem genuine_positive_site_sum {Q:ShellQuery}{K B:ℝ}(K1:1≤K){p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (tri:ThreePrices Q p B) (wide:64*Q.inner≤Q.outer):
    physicalPositiveMass _ (finite_boxAround Q.center Q.outer) Q.event p≤
      totalSiteBudget K B*(Q.scale*anchorWeight Q):=by
  let A:Finset Site:=(finite_boxAround Q.center Q.outer).toFinset
  let mass:Site→ℝ:=flagPrice Q p
  let d:Site→ℕ:=latticeDist Q.center
  let e:=phaseExponent Q.whites Q.inner
  let o:=freeExponent Q.whites
  let R:ℝ:=Q.inner
  let T:ℝ:=Q.outer
  let W:=anchorWeight Q
  let Z:=Q.scale*W
  have rp:0<R:=by dsimp only [R];exact_mod_cast Q.pos
  have tp:0<T:=by dsimp only [T];exact_mod_cast Q.pos.trans_le Q.ordered
  have rt:R≤T:=by dsimp only [R,T];exact_mod_cast Q.ordered
  have r1:1≤R:=by dsimp only [R];exact_mod_cast Q.pos
  have K0:=zero_le_one.trans K1
  have gs:0≤gateFactor:=by unfold gateFactor;positivity
  have single:0≤oneGateBudget K B:=mul_nonneg (graded_price_nonneg K1) (mul_nonneg K0 gs)
  have wBudget:0≤wallBudget:=by
    unfold wallBudget cornerBudget
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (dyadicCountConstant_pos (by norm_num:(31/32:ℝ)<1)).le) (dyadicCountConstant_pos (by norm_num:(9/32:ℝ)<1)).le) (by positivity)
  have both:0≤bothGateBudget K B:=mul_nonneg single (mul_nonneg K0 gs)
  have ex:=query_exponents Q
  have diff:e-o=0 ∨ e-o=1/4:=ex.2.2.2.2
  have g0:0≤e-o:=by rcases diff with h|h <;> linarith only [h]
  have g1:e-o<3/4:=by rcases diff with h|h <;> linarith only [h]
  have ival:(R/T)^o*R^(3/4:ℝ)≤Z:=inner_gain rp tp rt g1.le
  have trivial:(R/T)^o≤Z:=(le_mul_of_one_le_right (Real.rpow_nonneg (div_nonneg rp.le tp.le) _) (Real.one_le_rpow r1 (by norm_num))).trans ival
  have Z0:0≤Z:=((Real.rpow_nonneg (div_nonneg rp.le tp.le) o).trans trivial)
  have shape(x:Site):x∈A ↔ x∈boxAround Q.center Q.outer:=Set.Finite.mem_toFinset _
  let : Fintype (boxAround Q.center Q.outer):=(finite_boxAround Q.center Q.outer).fintype
  have mass_eq:physicalPositiveMass _ (finite_boxAround Q.center Q.outer) Q.event p=∑x∈A,mass x:=by
    change (∑x:boxAround Q.center Q.outer,mass x.val)=_
    exact (Finset.sum_subtype A shape mass).symm
  rw [mass_eq]
  have estimate:(∑x∈A,mass x)≤1089*(K*gateFactor)*Z+(oneGateBudget K B*wallBudget)*Z+
        (oneGateBudget K B*wallBudget)*Z+(bothGateBudget K B*maxRadial)*Z:=by
    apply finite_four_zones A mass (fun x=>d x≤16) (fun x=>d x≤2*Q.inner) (fun x=>Q.outer≤3*d x)
    · intro U sub near
      have inc:(U:Set Site)⊆boxAround Q.center 16:=fun x hx=>near x hx
      have card:=Set.ncard_le_ncard inc (finite_boxAround Q.center 16)
      rw [Set.ncard_coe_finset,ncard_boxAround] at card
      have count:(U.card:ℝ)≤1089:=by exact_mod_cast (show U.card≤1089 from card)
      let C:=K*gateFactor
      have H:0≤C:=mul_nonneg K0 gs
      calc _≤∑_x∈U,C*(R/T)^o:=sum_le_sum (fun x hx=>true_microscopic_site K1 cp lower ⟨x,(shape _).mp (sub hx)⟩ wide (near x hx))
           _=(U.card:ℝ)*(C*(R/T)^o):=by rw [sum_const,nsmul_eq_mul]
           _≤1089*(C*Z):=mul_le_mul count (mul_le_mul_of_nonneg_left trivial H) (mul_nonneg H (Real.rpow_nonneg (div_nonneg rp.le tp.le) _)) (by norm_num)
           _=_:=by dsimp only [C];ring
    · intro U sub near
      have C0:=mul_nonneg single (Real.rpow_nonneg (div_nonneg rp.le tp.le) o)
      have bound:=true_local_wall_sum U Q.center Q.pos near C0 mass (by
        intro x hx
        by_cases wall:Q.inner≤d x
        · exact actual_inner_site K1 cp lower tri ⟨x,(shape _).mp (sub hx)⟩ wide wall (near x hx)
        · change (siteLaw p).real (shellTimeFlag Q.whites Q.center Q.inner Q.outer x)≤_
          rw [flag_empty_before_source (lt_of_not_ge wall),measureReal_empty]
          apply mul_nonneg C0 (mul_nonneg (Real.rpow_nonneg ?_ _) (Real.rpow_nonneg ?_ _))
          · unfold axialWallDepth;positivity
          · unfold axialCornerDepth;positivity)
      apply bound.trans
      calc _=(oneGateBudget K B*wallBudget)*((R/T)^o*R^(3/4:ℝ)):=by ring
           _≤_:=mul_le_mul_of_nonneg_left ival (mul_nonneg single wBudget)
    · intro U sub near
      have cover(x:Site) (hx:x∈U):d x≤2*Q.outer:=(show d x≤Q.outer from (shape _).mp (sub hx)).trans (by omega)
      have H:=true_local_wall_sum U Q.center (Q.pos.trans_le Q.ordered) cover (mul_nonneg single (anchorWeight_pos Q).le) mass
         (fun x hx=>actual_outer_site K1 cp lower tri ⟨x,(shape _).mp (sub hx)⟩ wide (near x hx))
      apply H.trans_eq
      change _=(oneGateBudget K B*wallBudget)*((Q.outer:ℝ)^(3/4:ℝ)*anchorWeight Q)
      ring
    · intro U sub near
      have inc:(U:Set Site)⊆boxAround Q.center Q.outer:=fun _ h=>(shape _).mp (sub h)
      have H:=middle_gate_sum U Q.center Q.pos Q.ordered inc g0 g1 both mass (fun x hx=>actual_middle_site K1 cp lower tri
        ⟨x,(shape _).mp (sub hx)⟩ (Nat.le_of_lt (lt_of_not_ge (near x hx).1)) (lt_of_not_ge (near x hx).2.1) (lt_of_not_ge (near x hx).2.2))
      have G:radialBudget (5/4+e-o)≤maxRadial:=by
        rcases diff with h|h
        · rw [show 5/4+e-o=5/4 by linarith only [h]];exact le_max_left _ _
        · rw [show 5/4+e-o=3/2 by linarith only [h]];exact le_max_right _ _
      exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left G both) Z0)
  apply estimate.trans_eq
  unfold totalSiteBudget
  dsimp only [Z,W]
  ring

#print axioms genuine_positive_site_sum
end KiwiLean.R404.Triangular.ArmMenger