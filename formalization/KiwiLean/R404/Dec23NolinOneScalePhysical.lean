import KiwiLean.R404.Dec23NolinOneScaleExponential
import KiwiLean.R404.Dec23NolinCrossingLength
import KiwiLean.R404.Dec23OutsideFromRawRectangles
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.TriangularRepresentativeExistence
import KiwiLean.R404.TriangularSupercriticalCrossing
/-! Genuine finite-size criterion in the physical tests of R404. Only one
minority-color crossing near criticality is needed; neither all-radii
exponential decay nor any estimate away from criticality is an input. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Pivotal RectPivotal

private def minorityRegion (n:ℕ):Set Config:=horizontalRect (n:ℤ) (-8*(n:ℤ)) n (16*n)

private theorem open_in_region {n:ℕ}:openHorizontalCrossing n ⊆ minorityRegion n := by
  rintro ω ⟨r,opened⟩
  obtain w:=r.vertices_connected (mem_range_self 0) (mem_range_self (Fin.last (r.length+1)))
  refine ⟨_,_,r.left,by rw [r.right];ring,w.mono ?_⟩
  rintro z h
  obtain ⟨i,rfl⟩:=h
  have box:=r.inside i
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=box
  change _ ≤ (r.path i).1 at h1
  change (r.path i).1 ≤ 2*(n:ℤ) at h2
  change -(3*(n:ℤ)) ≤ (r.path i).2 at h3
  change (r.path i).2 ≤ 3*(n:ℤ) at h4
  refine ⟨opened (mem_range_self i),?_⟩
  change ((n:ℤ) ≤ (r.path i).1 ∧ (r.path i).1 ≤ (n:ℤ)+n) ∧ (-8*(n:ℤ)≤(r.path i).2 ∧ (r.path i).2 ≤ -8*(n:ℤ)+(16*n:ℕ))
  push_cast
  omega

private theorem closed_in_flipped_region {n:ℕ}:wideClosedCrossing n ⊆ R398.flipColors ⁻¹' minorityRegion n := by
  rintro ω ⟨l,r,hl,hr,w⟩
  refine ⟨_,_,hl,by rw [hr];ring,w.mono ?_⟩
  intro z hz
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=hz.2
  change _ ≤ z.1 at h1
  change z.1 ≤ 2*(n:ℤ) at h2
  change -(8*(n:ℤ)) ≤ z.2 at h3
  change z.2 ≤ 8*(n:ℤ) at h4
  refine ⟨by change (!ω z)=true;rw [show ω z=false from hz.1];rfl,?_⟩
  change ((n:ℤ) ≤ z.1 ∧ z.1 ≤ (n:ℤ)+n) ∧ (-8*(n:ℤ)≤z.2 ∧ z.2 ≤ -8*(n:ℤ)+(16*n:ℕ))
  push_cast
  omega

theorem both_tests_from_easy (p:Icc (0:ℝ) 1) {s:ℕ}(sp:0<s) :
    (siteLaw p).real (openHorizontalCrossing s) ≤ 29*easyCross p s ∧
    (siteLaw p).real (wideClosedCrossing s) ≤ 29*easyCross (unitInterval.symm p) s := by
  have H (q:Icc (0:ℝ) 1):(siteLaw q).real (minorityRegion s) ≤ 29*easyCross q s := by
    convert tall_crossing_bound q sp 14 (s:ℤ) (-8*(s:ℤ)) using 1 <;> norm_num [minorityRegion]
  constructor
  · exact (measureReal_mono open_in_region (measure_ne_top _ _)).trans (H p)
  apply (measureReal_mono (μ:=siteLaw p) closed_in_flipped_region (measure_ne_top _ _)).trans
  have m:MeasurableSet (minorityRegion s):=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  rw [(measurePreserving_flipColors p).measureReal_preimage m.nullMeasurableSet]
  exact H _

private theorem easy_all_sizes (p:Icc (0:ℝ) 1){n:ℕ}(hn:0<n)(seed:81*easyCross p n≤exp (-1))(m:ℕ):
    easyCross p m ≤ exp 1 * exp (-(m:ℝ)/(2*((n:ℝ)+1))) := by
  by_cases hm:n≤m
  · apply (exponential_above_small_easy p hn hm seed).trans
    exact le_mul_of_one_le_left (exp_pos _).le (by simpa only [exp_zero] using exp_le_exp.mpr (by norm_num : (0:ℝ)≤1))
  apply (show easyCross p m≤1 from measureReal_le_one).trans
  rw [←exp_add]
  apply (show 1=exp 0 from exp_zero.symm).le.trans
  apply exp_le_exp.mpr
  have H:(m:ℝ)<n:=by exact_mod_cast lt_of_not_ge hm
  have d:0<2*((n:ℝ)+1):=by positivity
  have c:-(1:ℝ)≤ -(m:ℝ)/(2*((n:ℝ)+1)):=by
    apply (le_div_iff₀ d).mpr
    linarith only [H,Nat.cast_nonneg (α:=ℝ) n]
  linarith only [c]

/-- At just one scale comparable on the upper side to |p-1/2|^{-4/3}
and only near 1/2. This is obtained below from concrete Nolin
(3.1), (7.22), and the Kesten upper product, not an all-scales estimate. -/
def NearEasySeed : Prop :=
  ∃u K:ℝ,0<u ∧ 0<K ∧ ∀p:Icc (0:ℝ) 1,p≠critical→|(p:ℝ)-(critical:ℝ)|≤u →
    ∃n:ℕ,0<n ∧ (n:ℝ)+1≤K*referenceRadius p ∧ 81*easyCross (minority p) n≤exp (-1)

theorem easy_seed_all_probabilities (near:NearEasySeed):
    ∃K:ℝ,0<K ∧ ∀p:Icc (0:ℝ) 1,(p:ℝ)≠1/2 →
    ∃n:ℕ,0<n ∧ (n:ℝ)+1≤K*referenceRadius p ∧ 81*easyCross (minority p) n≤exp (-1) := by
  obtain ⟨u,K,up,Kp,H⟩:=near
  let h:=min u (1/4:ℝ)
  have hp:0<h:=lt_min up (by norm_num)
  have hu:h≤u:=min_le_left _ _
  have h4:h≤1/4:=min_le_right _ _
  let q:Icc (0:ℝ) 1:=⟨1/2-h,by constructor <;> linarith⟩
  have gap:|(q:ℝ)-(critical:ℝ)|=h := by
    change |1/2-h-1/2|=h
    rw [show (1:ℝ)/2-h-1/2= -h by ring,abs_neg,abs_of_pos hp]
  have ng:q≠critical:=by intro he;rw[he,sub_self,abs_zero] at gap;linarith
  obtain ⟨N,Np,Nsize,Nsmall⟩:=H q ng (gap.trans_le hu)
  let Z:=max K ((N:ℝ)+1)
  have Zp:0<Z:=Kp.trans_le (le_max_left _ _)
  refine ⟨Z,Zp,?_⟩
  intro p pc
  have notc:p≠critical:=fun he=>pc (by rw [he];rfl)
  have T:=referenceRadius_ge_one p pc
  by_cases close:|(p:ℝ)-(critical:ℝ)|≤u
  · obtain ⟨n,np,sz,small⟩:=H p notc close
    exact ⟨n,np,sz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans T)),small⟩
  have cmp:minority p≤minority q := by
    change (minority p:ℝ)≤(minority q:ℝ)
    rw [minority_formula,minority_formula]
    change |(q:ℝ)-1/2|=h at gap
    change ¬|(p:ℝ)-1/2|≤u at close
    rw [gap]
    linarith only [hu,lt_of_not_ge close]
  have mono:easyCross (minority p) N ≤ easyCross (minority q) N := siteLaw_real_mono_of_increasing cmp
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)) (upper_increasing (upper_horizontalRect 0 0 N (2*N)))
  exact ⟨N,Np,(le_max_right K ((N:ℝ)+1)).trans (le_mul_of_one_le_right Zp.le T),by linarith only [Nsmall,mono]⟩

theorem outside_decay_from_one_measured_scale (near:NearEasySeed):OffCriticalCrossingDecay := by
  obtain ⟨K,Kp,H⟩:=easy_seed_all_probabilities near
  let c:ℝ:=1/(2*K)
  have cp:0<c:=by dsimp[c];positivity
  refine ⟨29*exp 1,c,by positivity,cp,?_⟩
  intro p pc
  obtain ⟨n,np,sz,seed⟩:=H p pc
  have tp:0<referenceRadius p:=zero_lt_one.trans_le (referenceRadius_ge_one p pc)
  have bound (s:ℕ):29*easyCross (minority p) s≤29*exp 1*exp (-(c*((s:ℝ)/referenceRadius p))) := by
    have d:0<2*((n:ℝ)+1):=by positivity
    have lo:=div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) s) d (by linarith only [sz] : 2*((n:ℝ)+1)≤2*(K*referenceRadius p))
    have ident:(s:ℝ)/(2*(K*referenceRadius p))=c*((s:ℝ)/referenceRadius p):=by dsimp[c];ring
    rw [ident] at lo
    have E:=exp_le_exp.mpr (neg_le_neg lo)
    rw [←neg_div] at E
    calc 29*easyCross (minority p) s ≤ 29*(exp 1*exp (-(s:ℝ)/(2*((n:ℝ)+1)))) :=
           mul_le_mul_of_nonneg_left (easy_all_sizes _ np seed s) (by norm_num)
         _ ≤ 29*exp 1*exp (-(c*((s:ℝ)/referenceRadius p))) :=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left E (by positivity)
  rcases le_total p (unitInterval.symm p) with low|high
  · left
    intro s sp
    simpa only [minority,min_eq_left low] using (show (siteLaw p).real (openHorizontalCrossing s)≤_ from
      (both_tests_from_easy p sp).1.trans (by simpa only [minority,min_eq_left low] using bound s))
  · right
    intro s sp
    exact (both_tests_from_easy p sp).2.trans (by simpa only [minority,min_eq_right high] using bound s)

#print axioms both_tests_from_easy
#print axioms easy_seed_all_probabilities
#print axioms outside_decay_from_one_measured_scale
end KiwiLean.R404.Triangular.Nolin