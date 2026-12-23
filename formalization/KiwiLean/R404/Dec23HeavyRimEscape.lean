import KiwiLean.R404.Dec23HeavyRimPrices
import KiwiLean.R404.Dec23UniformMajorityRings
/-! Genuine finite-size cutoff for boundedly supported reads, including
the supercritical infinite cluster, via heavy open or sealed closed rims. -/
noncomputable section
namespace KiwiLean.R404.Triangular.HeavyRim
open Set MeasureTheory Pivotal RectPivotal RecordCross KiwiLean.R398.Arm
open scoped ENNReal Classical
def safeRing (t u:ℕ):Set Config:=trial t u ∪ closedShortcutCircuit 0 (512*t)

theorem safe_reads {t:ℕ}(tp:0<t)(u:ℕ):ReadsColors (band t) (safeRing t u):=by
  intro w v eq
  apply or_congr ((trial_reads_and_increases tp u).1 eq)
  rw [closedCircuit_eq_pullback]
  apply readsColors_openSurroundingCircuit _ _
  intro x hx
  have H0:(512*t)/2≤latticeDist 0 x:=hx.1
  have H1:latticeDist 0 x≤512*t:=hx.2
  exact congrArg Bool.not (eq (show x∈band t by change ¬latticeDist 0 x≤32*t ∧ latticeDist 0 x≤640*t;omega))

theorem safe_probability {K k:ℝ}(K0:0≤K)(kp:0<k)
    (arms:∀x:Site,∀r:ℕ,0<r→ k*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm x r) ∧
       (siteLaw critical).real (fullPlaneArm x r)≤K*(r:ℝ)^(-armExponent)):
    ∃q:ℝ,0<q ∧ q≤1 ∧ ∀ t:ℕ,20≤t→∀p:Icc (0:ℝ) 1,q≤(siteLaw p).real (safeRing t (reservoirCoreThreshold k (8*t))):=by
  obtain ⟨b,bp,positive⟩:=true_majority_heavy_ring K0 kp arms
  obtain ⟨g,gp,openRing⟩:=critical_record_rings
  refine ⟨min b g,lt_min bp gp,(min_le_right _ _).trans ((openRing 0 20 le_rfl).trans measureReal_le_one),?_⟩
  intro t wide p
  rcases le_total (critical:ℝ) (p:ℝ) with cp|pc
  · exact (min_le_left _ _).trans ((positive t wide p cp).trans (measureReal_mono subset_union_left (measure_ne_top _ _)))
  · have fair:g≤(siteLaw critical).real (openSurroundingCircuit 0 (512*t)):=openRing 0 _ (by omega)
    have read:Pivotal.ReadsSites (circuitTestBand 0 (512*t)) (openSurroundingCircuit 0 (512*t)):=
      fun _ _ h=>readsColors_openSurroundingCircuit _ _ (fun x hx=>h x hx)
    have cmp:(critical:ℝ)≤unitInterval.symm p:=by
      change 1/2≤1-(p:ℝ);change (p:ℝ)≤1/2 at pc;linarith
    have low:g≤(siteLaw p).real (closedShortcutCircuit 0 (512*t)):=by
      rw [measureReal_closedCircuit];exact fair.trans (read.mono_prob (finite_circuitTestBand _ _) (openSurroundingCircuit_increasing ..) cmp)
    exact (min_le_right _ _).trans (low.trans (measureReal_mono subset_union_right (measure_ne_top _ _)))

def stride (t i:ℕ):ℕ:=t*32^i
theorem stride_mono (t:ℕ):Monotone (stride t):=fun _ _ h=>Nat.mul_le_mul_left _ (pow_right_mono₀ (by norm_num:(1:ℕ)≤32) h)
theorem stride_later (t:ℕ){i j:ℕ}(h:i<j):32*stride t i≤stride t j:=by
  have next:32*stride t i=stride t (i+1):=by unfold stride;rw [pow_succ];ring
  exact next ▸ stride_mono t (Nat.succ_le_of_lt h)
theorem bands_apart (t:ℕ)(tp:0<t):Pairwise (fun i j:ℕ=>Disjoint (band (stride t i)) (band (stride t j))):=by
  have go {i j:ℕ}(h:i<j):Disjoint (band (stride t i)) (band (stride t j)):=by
    obtain B:=stride_later t h
    have sp:0<stride t i:=Nat.mul_pos tp (by positivity)
    apply Set.disjoint_left.mpr
    intro x xi xj
    have ix:latticeDist 0 x≤640*stride t i:=xi.2
    have jx:¬latticeDist 0 x≤32*stride t j:=xj.1
    omega
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim go (fun h=>(go h).symm)

def fullStatistic (f:ℕ→ℝ)(w:Config):ℝ:=if (originCluster w).Finite then f (originCluster w).ncard else 0
def boxStatistic (f:ℕ→ℝ)(N:ℕ)(w:Config):ℝ:=f (originCluster w∩boxAround 0 N).ncard

theorem crop_disagreement {t n N s:ℕ}(wide:20≤t)(fits:640*stride t n≤N)(sN:s≤N)(u:Fin n→ℕ)
    (f:ℕ→ℝ)(above:∀ i:Fin n,∀a:ℕ,u i≤a→f a=0):
    {w|fullStatistic f w≠boxStatistic f N w}⊆fullPlaneArm 0 s ∩ ⋂i:Fin n,(safeRing (stride t i.val) (u i))ᶜ:=by
  intro w different
  have leaves:¬originCluster w⊆boxAround 0 N:=by
    intro inside
    have fin:=(finite_boxAround 0 N).subset inside
    exact different (by simp only [fullStatistic,boxStatistic,ite_eq_left_iff,fin,ite_true,Set.inter_eq_left.mpr inside])
  obtain ⟨y,root,far⟩:=Set.not_subset.mp leaves
  have over:N<latticeDist 0 y:=Nat.lt_of_not_ge far
  have path:=mem_originCluster_iff_walk.mp root
  refine ⟨⟨y,sN.trans over.le,path⟩,mem_iInter.mpr ?_⟩
  intro i good
  let a:=stride t i.val
  have ts:t≤a:=Nat.le_mul_of_pos_right _ (by positivity)
  have last:a≤stride t n:=stride_mono _ i.isLt.le
  have room:640*a≤N:=(Nat.mul_le_mul_left _ last).trans fits
  rcases good with tr|⟨C,cClosed⟩
  · have localCap:=trial_forces_mass (wide.trans ts) tr (show w∈fullPlaneArm 0 (513*a) from ⟨y,by omega,path⟩)
    have nested:originCluster w∩boxAround 0 (640*a)⊆originCluster w∩boxAround 0 N:=
      inter_subset_inter_right _ (fun _ hx=>(show latticeDist _ _≤640*a from hx).trans room)
    have cap:=localCap.trans (Set.ncard_le_ncard nested ((finite_boxAround 0 N).subset inter_subset_right))
    have small:boxStatistic f N w=0:=above i _ cap
    apply different
    rw [small,fullStatistic]
    split
    · rename_i finite
      exact above i _ (cap.trans (Set.ncard_le_ncard inter_subset_left finite))
    · rfl
  · have wideA:20≤512*a:=by omega
    have start:0∈C.inside:=C.inner_box_inside wideA (by simp [boxAround,latticeDist_self])
    have finish:y∉C.inside:=by intro inC;have :latticeDist 0 y≤512*a:=C.inside_subset_box inC;omega
    rcases PeriodicPlateau.stays_or_hits_rim C start path with stop|⟨z,zb,walk⟩
    · exact finish stop.1
    · have h:w z=true:=walk.target_mem.1
      have off:w z=false:=cClosed z zb
      rw [off] at h;contradiction

#print axioms safe_probability
#print axioms crop_disagreement
end KiwiLean.R404.Triangular.HeavyRim
