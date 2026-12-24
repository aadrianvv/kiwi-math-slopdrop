import KiwiLean.S0007.TwoCoreGeodesic
import KiwiLean.S0007.HeavyObjective
import KiwiLean.S0007.CoreExtraction
import KiwiLean.S0007.CorridorSeal

/-! No asymptotic or resistance margin remains in the local insertion
criterion. Every two vertices within two steps of the same end whose
common-neighbour set has ≥⌈2√n⌉ members are adjacent at an extremizer.
The loose constants permit an elementary integer cutoff. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma quantitative_switch_margin {q n H M W K c u v : ℝ} {D O : ℕ}
    (hq : 10^10≤q) (hn : n=q^4) (hH : q^2≤H) (hH' : H≤q^2+1)
    (hM : 0≤M) (hM' : M≤6*n^2/25) (hW : 11*n^2/100≤W)
    (hK : K≤n^3/54+n^2*H+25*n^3/(8*H))
    (hD : 332*n/1000≤D) (hO : (O:ℝ)≤655*q^2) (hk : 2*q^2≤c)
    (hu : u≤2) (hv : v≤2) :
    2*(M+2)^2<c^2*((2*((D-2-2*O:ℕ):ℝ)-u-v)*W-2*K) := by
  have qp : 0<q := by linarith
  have np : 0<n := by rw [hn]; positivity
  have hp : 0<H := (sq_pos_of_pos qp).trans_le hH
  have huge : 2000000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have small : q^8≤q^10 := by
    have := mul_le_mul_of_nonneg_right (show 1≤q^2 by linarith) (show 0≤q^8 by positivity)
    nlinarith only [this]
  have rat : n^2*H≤2*q^10 := by
    have := mul_le_mul_of_nonneg_left hH' (sq_nonneg n)
    rw [hn] at this ⊢
    nlinarith only [this,small]
  have rat' : 25*n^3/(8*H)≤4*q^10 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have := mul_le_mul_of_nonneg_left hH (show 0≤q^10 by positivity)
    rw [hn];nlinarith only [this,show 0≤q^12 by positivity]
  have gap := mul_le_mul_of_nonneg_right huge (show 0≤q^10 by positivity)
  have kbd : K≤19*n^3/1000 := by
    calc _ ≤ n^3/54+6*q^10 := by linarith only [hK,rat,rat']
         _ ≤ _ := by rw [hn];nlinarith only [gap,show 0≤q^10 by positivity]
  have g : 33*n/100≤((D-2-2*O:ℕ):ℝ)-2 := by
    have castSub (i j : ℕ) : (i:ℝ)-j≤((i-j:ℕ):ℝ) := by
      by_cases hj : j ≤ i
      · rw [Nat.cast_sub hj]
      · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast (show i ≤ j by omega))
    have cx := castSub D 2
    have cy := castSub (D-2) (2*O)
    push_cast at cx cy
    have z := mul_le_mul_of_nonneg_right huge (sq_nonneg q)
    have err : 1310*q^2+4≤n/1000 := by rw [hn]; nlinarith only [z,huge]
    linarith only [cx,cy,hD,hO,err,np]
  have numer : n^3/30≤(2*((D-2-2*O:ℕ):ℝ)-u-v)*W-2*K := by
    have low : 66*n/100≤2*((D-2-2*O:ℕ):ℝ)-u-v := by linarith only [g,hu,hv]
    have prod := mul_le_mul low hW (by positivity : 0≤11*n^2/100) (by linarith : 0≤2*((D-2-2*O:ℕ):ℝ)-u-v)
    nlinarith only [prod,kbd,show 0≤n^3 by positivity]
  have size : M+2≤n^2/4 := by
    have nn : 200≤n^2 := by
      rw [hn]; have h := sq_nonneg (q^2-1); have h' := sq_nonneg (q^4-1)
      nlinarith only [h,h',huge]
    linarith only [hM',nn]
  have lhs := pow_le_pow_left₀ (show 0≤M+2 by linarith) size 2
  have c2 : 4*n≤c^2 := by
    have hh := pow_le_pow_left₀ (show 0≤2*q^2 by positivity) hk 2
    rw [hn];nlinarith only [hh]
  have rhs := mul_le_mul c2 numer (by positivity : 0≤n^3/30) (sq_nonneg c)
  nlinarith only [lhs,rhs,show 0<n^4 by positivity]

/-- Every ingredient of the analytic short-edge margin is supplied
explicitly by the actual two-core path, its complement, and degree masses. -/
theorem explicit_near_core_forcing (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hc : G.Connected) (A B : Finset V) {a b : V} (p : G.Walk a b)
    (ha : a∈A) (hb : b∈B) (hmin : ∀ i∈A,∀ j∈B,p.length≤G.dist i j)
    (x₀ : V) (q : ℝ) (h k : ℕ) (hh : 0<h) (hq : 10^10≤q)
    (hn : (Fintype.card V:ℝ)=q^4) (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1) (hk : 2*q^2≤k)
    (hM : volume (ofGraph G hc)≤6*(Fintype.card V:ℝ)^2/25)
    (hW : 11*(Fintype.card V:ℝ)^2/100≤massOn (degreeMass (ofGraph G hc)) B)
    (hD : 332*(Fintype.card V:ℝ)/1000≤p.length)
    (hO : (((A∪B)∪corridorInterior p)ᶜ.card:ℝ)≤655*q^2)
    (hmax : ∀ x y, randomTarget (ofGraph (G ⊔ SimpleGraph.edge x y)
      (hc.mono le_sup_left)) x₀≤randomTarget (ofGraph G hc) x₀) :
    ∀ x y : V, (∃ i∈A,G.dist i x≤2) → (∃ j∈A,G.dist j y≤2) → x≠y →
    ∀ C : Finset V,k≤C.card → (∀ z∈C,G.Adj x z ∧ G.Adj y z) → G.Adj x y := by
  intro x y hx hy hxy C hC hadj
  obtain ⟨i,hi,hix⟩ := hx
  obtain ⟨j,hj,hjy⟩ := hy
  let E := ((A∪B)∪corridorInterior p)ᶜ
  have cover (v : V) : v∈A ∨ v∈B ∨ v∈E ∨ ∃ l≤p.length,v=p.getVert l := by
    by_cases h₁ : v∈A
    · exact Or.inl h₁
    by_cases h₂ : v∈B
    · exact Or.inr (Or.inl h₂)
    by_cases h₃ : v∈E
    · exact Or.inr (Or.inr (Or.inl h₃))
    have hI : v∈corridorInterior p := by simpa [E,h₁,h₂] using h₃
    obtain ⟨l,_,hl,hv⟩ := (mem_corridorInterior p v).mp hI
    exact Or.inr (Or.inr (Or.inr ⟨l,hl.le,hv⟩))
  have qp : 0<q := by linarith
  have Cbound : 2*q^2≤(C.card:ℝ) := hk.trans (by exact_mod_cast hC)
  have nz : 0<C.card := by
    exact_mod_cast (show (0:ℝ)<C.card from lt_of_lt_of_le (by positivity) Cbound)
  apply force_corridor_edge G hc A B E C (s:=i) (t:=j) p ha hb hi hj hmin cover x₀
    (hmax x y) hxy (card_pos.mp nz) (fun z hz ↦ (hadj z hz).1) (fun z hz ↦ (hadj z hz).2)
  exact quantitative_switch_margin hq hn hH hH' (volume_pos _).le hM hW
    (arbitrary_graph_threshold_upper G hc x₀ h hh) hD hO Cbound (by exact_mod_cast hix) (by exact_mod_cast hjy)

/-- The heavy mass and volume inputs of explicit_near_core_forcing are
numerical consequences of the extracted square deficits. The 0.335n
bounds concern the two *sides*; the 0.332n bound concerns one actual cell. -/
theorem extracted_mass_caps {q n H a b A W M : ℝ} (hq : 10^10≤q) (hn : n=q^4)
    (hH : H≤q^2+1) (ha : 0≤a) (hb : 0≤b) (ha' : a≤335*n/1000) (hb' : b≤335*n/1000)
    (hM : M≤a^2+b^2+n*H) (hA : 332*n/1000≤A) (hW : A^2-W≤90*q^6) :
    M≤6*n^2/25 ∧ 11*n^2/100≤W := by
  have qp : 0<q := by linarith
  have np : 0<n := by rw [hn];positivity
  have huge : 2000000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have h₁ := pow_le_pow_left₀ ha ha' 2
  have h₂ := pow_le_pow_left₀ hb hb' 2
  have h₃ := pow_le_pow_left₀ (show 0≤332*n/1000 by positivity) hA 2
  have hh := mul_le_mul_of_nonneg_left hH np.le
  have g₁ := mul_le_mul_of_nonneg_right huge (show 0≤q^4 by positivity)
  have g₂ := mul_le_mul_of_nonneg_right huge (show 0≤q^6 by positivity)
  rw [hn] at h₁ h₂ h₃ hh hM ⊢
  constructor <;> nlinarith only [hM,h₁,h₂,h₃,hh,huge,g₁,g₂,hW]

/-- At the best cut the whole volume is no greater than the two square
budgets plus the light-degree mass. Each actual selected fiber has
physical degree mass at least its heavy mass Wq. -/
theorem actual_degree_mass_caps (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (h : ℕ) (L : Finset (heavyGraph G h).ConnectedComponent) :
    let f := clusterMap G h
    let a := fun p ↦ (activeSize G h p:ℝ)
    let w := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
    let W := pushWeight f w
    (∀ p,W p≤(a p)^2) →
    volume (ofGraph G hc)≤(∑p∈L,a p)^2+(∑p∈Lᶜ,a p)^2+(Fintype.card V:ℝ)*h ∧
      ∀ p,W p≤massOn (degreeMass (ofGraph G hc)) (clusterFiber G h p) := by
  classical
  let f := clusterMap G h
  let a := fun p ↦ (activeSize G h p:ℝ)
  let w := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
  let W := pushWeight f w
  change (∀ p,W p≤(a p)^2) → _
  intro hsq
  let d := degreeMass (ofGraph G hc)
  let l (i : V) := if h≤G.degree i then (0:ℝ) else G.degree i
  have fd (i : V) : d i=(G.degree i:ℝ) := by
    change (∑j,if G.Adj i j then (1:ℝ) else 0)=_
    rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter];simp
  have de : d=w+l := by
    funext i;by_cases he : h≤G.degree i <;> simp [fd,w,l,he]
  have cap (i : V) : l i≤h := by
    by_cases he : h≤G.degree i
    · simp [l,he]
    · simp only [l,ite_eq_right he];exact_mod_cast (show G.degree i≤h by omega)
  have light : weightMass l≤(Fintype.card V:ℝ)*h := by
    simpa [weightMass,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ cap i)
  have part (S : Finset _) : (∑p∈S,W p)≤(∑p∈S,a p)^2 :=
    (Finset.sum_le_sum (fun p _ ↦ hsq p)).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg (fun p _ ↦ Nat.cast_nonneg _))
  have tot : (∑p∈L,W p)+(∑p∈Lᶜ,W p)=weightMass w := by
    rw [Finset.sum_add_sum_compl]; exact pushWeight_total f w
  constructor
  · change weightMass d≤_
    rw [de,weightMass_add]
    linarith only [part L,part Lᶜ,tot,light]
  · intro p
    change (∑i,if f i=p then w i else 0)≤∑i,onSet d (clusterFiber G h p) i
    apply Finset.sum_le_sum
    intro i _
    by_cases hp : f i=p
    · have hmem : i∈clusterFiber G h p := (mem_clusterFiber G h).2 hp
      simp only [onSet,ite_eq_left hp,ite_eq_left hmem,fd]
      by_cases he : h≤G.degree i <;> simp [w,he]
    · have hmem : i∉clusterFiber G h p := fun hi ↦ hp ((mem_clusterFiber G h).1 hi)
      simp [hp,hmem,onSet]

/-- The canonical rounded prune-and-seal step. The hforce hypothesis is
precisely the conclusion of explicit_near_core_forcing, not an additional
graph hypothesis once the two core bounds have been established. -/
theorem large_sealed_core (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (t k : ℕ) (q : ℝ) (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    (hA : 332*(Fintype.card V:ℝ)/1000≤A.card)
    (ht : (Fintype.card V:ℝ)/20≤t) (ht' : (t:ℝ)≤(Fintype.card V:ℝ)/20+1)
    (hk : 2*q^2≤k) (hk' : (k:ℝ)≤2*q^2+1)
    (hmiss : ((∑x∈A,(absent G A x).card:ℕ):ℝ)≤90*q^6)
    (hforce : ∀ x y : V,(∃ i∈A,G.dist i x≤2) → (∃ j∈A,G.dist j y≤2) → x≠y →
      ∀ C : Finset V,k≤C.card → (∀ z∈C,G.Adj x z ∧ G.Adj y z) → G.Adj x y) :
    let P := pruned G A t
    let S := corridorSeal G P
    (A.card:ℝ)-P.card≤1800*q^2 ∧ P⊆S ∧ G.IsClique (S : Set V) ∧
      (∀ a∈P,∀ x∈S,G.dist a x≤1) ∧ (∀ z∉S,(S.filter (G.Adj z)).card<k) := by
  classical
  let P := pruned G A t
  have hsub : P⊆A := Finset.filter_subset _ _
  have ps := Finset.card_le_card hsub
  have qp : 0<q := by linarith
  have np : 0<(Fintype.card V:ℝ) := by rw [hn];positivity
  have large : 2000000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have gmul := mul_le_mul_of_nonneg_right large (sq_nonneg q)
  have slack : 2000*q^2+4≤(Fintype.card V:ℝ)/10 := by
    rw [hn];nlinarith only [gmul,large]
  have psR : (P.card:ℝ)≤A.card := by exact_mod_cast ps
  have drop : (A.card:ℝ)-P.card≤1800*q^2 := by
    have d := discarded_pruned G A t
    have dd : (t:ℝ)*((A.card-P.card:ℕ):ℝ)≤((∑x∈A,(absent G A x).card:ℕ):ℝ) := by exact_mod_cast d
    rw [Nat.cast_sub ps] at dd
    have hl := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr psR)
    apply (mul_le_mul_iff_right₀ (show 0<(Fintype.card V:ℝ)/20 by positivity)).mp
    rw [hn] at hl ⊢
    nlinarith only [hl,dd,hmiss]
  have pbig : k+2≤P.card := by
    exact_mod_cast (show (k:ℝ)+2≤P.card by linarith only [drop,hk',slack,hA,large,np])
  have enough : k+2*t≤A.card := by
    exact_mod_cast (show (k:ℝ)+2*t≤A.card by linarith only [hk',ht',slack,hA,large,np])
  have clique : G.IsClique (P : Set V) := by
    intro x hx y hy hxy
    have px := (Finset.mem_filter.mp (show x∈pruned G A t from hx)).2
    have py := (Finset.mem_filter.mp (show y∈pruned G A t from hy)).2
    have nb := commonIn_card G A x y
    apply hforce x y ⟨x,hsub hx,by simp⟩ ⟨y,hsub hy,by simp⟩ hxy (commonIn G A x y) (by omega)
    exact fun z hz ↦ (Finset.mem_filter.mp hz).2
  have kpos : 0<k := by exact_mod_cast (show (0:ℝ)<k by nlinarith only [hk,large])
  exact ⟨drop,corridorSeal_clique_and_cap G A P k kpos pbig hsub clique hforce⟩

omit [DecidableEq V] in
/-- The selected cell's squared heavy-mass deficit pays for every ordered
missing slot of its actual induced graph (including the diagonal). -/
theorem square_defect_covers_missing_slots (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℕ) (p : (heavyGraph G h).ConnectedComponent) :
    let C := clusterFiber G h p
    let W := pushWeight (clusterMap G h) (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
    ((∑x∈C,(absent G C x).card:ℕ):ℝ)≤(C.card:ℝ)^2-W p := by
  classical
  let C := clusterFiber G h p
  let g (i : V) := if h≤G.degree i then G.degree i else 0
  let W := pushWeight (clusterMap G h) (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
  have he : W p=((∑x∈C,g x:ℕ):ℝ) := by
    change (∑i,if clusterMap G h i=p then (if h≤G.degree i then (G.degree i:ℝ) else 0) else 0)=_
    unfold C clusterFiber
    rw [Finset.sum_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h₁ : clusterMap G h i=p <;> by_cases h₂ : h≤G.degree i <;> simp [h₁,h₂,g]
  have z := missing_slots_cluster G h p
  have zr : ((∑x∈C,g x:ℕ):ℝ)+((∑x∈C,(absent G C x).card:ℕ):ℝ)≤(C.card:ℝ)^2 := by
    exact_mod_cast z
  change _≤(C.card:ℝ)^2-W p
  linarith only [zr,he]

/-- The thresholds are attained as integers, rather than a pair of
hypothetical almost-sqrt quantities. -/
theorem realized_pruned_seal (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℕ) (α : (heavyGraph G h).ConnectedComponent) (q : ℝ)
    (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    (hA : 332*(Fintype.card V:ℝ)/1000≤(clusterFiber G h α).card)
    (hdefect : let A := clusterFiber G h α
      let W := pushWeight (clusterMap G h) (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
      (A.card:ℝ)^2-W α≤90*q^6)
    (force : ∀ x y : V,(∃ i∈clusterFiber G h α,G.dist i x≤2) →
      (∃ j∈clusterFiber G h α,G.dist j y≤2) → x≠y →
      ∀ C : Finset V,⌈2*q^2⌉₊≤C.card → (∀ z∈C,G.Adj x z ∧ G.Adj y z) → G.Adj x y) :
    let A := clusterFiber G h α
    let P := pruned G A ⌈(Fintype.card V:ℝ)/20⌉₊
    let S := corridorSeal G P
    (A.card:ℝ)-P.card≤1800*q^2 ∧ P⊆S ∧ G.IsClique (S : Set V) ∧
      (∀ a∈P,∀ x∈S,G.dist a x≤1) ∧ (∀ z∉S,(S.filter (G.Adj z)).card<⌈2*q^2⌉₊) := by
  exact large_sealed_core G _ _ _ q hq hn hA (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le
    (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le
    ((square_defect_covers_missing_slots G h α).trans hdefect) force

#print axioms realized_pruned_seal
#print axioms explicit_near_core_forcing
#print axioms actual_degree_mass_caps
#print axioms large_sealed_core
end
end KiwiLean.S0007
