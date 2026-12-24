import KiwiLean.R404.Dec24GPSHarrisShields
import KiwiLean.R404.Dec24GPSReferenceShortArms
import KiwiLean.R404.Dec24GPSRemoteReference

/-! The covariance replacement applies to a whole, genuinely *uncensored*
distant block. Unlike a truncation bound on short arms, its error carries
the actual joint coarse hitting probability all the way to the macroscopic
boundary. Harris is used only on increasing events and the decreasing
event that every shield failed. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal

private theorem screened_joint {c : ℝ} (rs : AnnularSearchRSW c) {U T : Set Site} (u : U.Finite)
    {a j : ℕ} (a0 : 20≤a) (room : boxAround 0 (a*4^j)⊆U)
    (far : Disjoint T (boxAround 0 (a*4^j))) {A : Set Site} {E : Set Config}
    (fin : A.Finite) (loc : SiteLocal A E) (up : IsUpperSet E) :
    let G:=wiredMeets U T
    let B:=project (exteriorCoordinates U a) ⁻¹' exteriorBoxRead U a T
    (1-(1-c)^j)*(siteLaw critical).real (E∩G) ≤ (siteLaw critical).real (E∩B) := by
  let G:=wiredMeets U T
  let B:=project (exteriorCoordinates U a) ⁻¹' exteriorBoxRead U a T
  let μ:=siteLaw critical
  have loss:=whole_joint_remote_error rs u a0 room far fin loc up
  have inc : E∩G ⊆ (E∩B)∪(E∩(G\B)) := by
    intro w h
    by_cases b:w∈B
    · exact Or.inl ⟨h.1,b⟩
    · exact Or.inr ⟨h.1,h.2,b⟩
  have dec := (measureReal_mono (μ:=μ) inc (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  change μ.real (E∩(G\B)) ≤ μ.real (E∩G)*(1-c)^j at loss
  change (1-(1-c)^j)*μ.real (E∩G) ≤ μ.real (E∩B)
  linarith only [dec,loss,show (1-(1-c)^j)*μ.real (E∩G)=μ.real (E∩G)-μ.real (E∩G)*(1-c)^j by ring]

private theorem unscreen {u v u' v' a D e k : ℝ} (ep : 0≤e) (eh : e≤1/2)
    (vp : 0≤v) (ap : 0≤a) (aD : a≤D) (kp : 0≤k) (fp : u'≤u) (hp : v'≤v)
    (sf : (1-e)*u≤u') (sh : (1-e)*v≤v') (price : |u'-a*v'|≤k*v') :
    |u-a*v|≤2*(k+e*D)*v := by
  obtain ⟨p1,p2⟩:=abs_sub_le_iff.mp price
  have uv : (1-e)*u ≤ (a+k)*v := calc
    _ ≤ u' := sf
    _ ≤ (a+k)*v' := by linarith only [p1,add_mul a k v']
    _ ≤ (a+k)*v := mul_le_mul_of_nonneg_left hp (add_nonneg ap kp)
  have tail : 0≤(k+e*D)*v:= mul_nonneg (add_nonneg kp (mul_nonneg ep (ap.trans aD))) vp
  have epart:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aD ep) vp
  have as := mul_le_mul_of_nonneg_left sh ap
  have ks := mul_le_mul_of_nonneg_left hp kp
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · by_cases s : u-a*v≤0
    · linarith only [s,tail,show 2*(k+e*D)*v=2*((k+e*D)*v) by ring]
    have fair := mul_le_mul_of_nonneg_right (show (1/2:ℝ)≤1-e by linarith only [eh]) (le_of_not_ge s)
    nlinarith only [uv,fair,epart]
  · nlinarith only [as,ks,p2,fp,epart,tail]

/-- Every remote target (single site or entire box) whose sites are
outside the buffer. No independence of wired branches and shield trials. -/
theorem uncensored_wired_response {p c ℓ : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) (lp : 1≤ℓ) {b m j : ℕ} (minB : 5≤b)
    (buffer : 20≤b*1024^m) (small_error : (1-c)^j≤1/2)
    (target : disk (100*ℓ)⊆boxAround 0 b) {z : Site} (near : z∈disk ℓ)
    {U V T : Set Site} (u : Domain U) (v : Domain V)
    (inU : boxAround 0 ((b*1024^m)*4^j)⊆U) (inV : boxAround 0 (b*1024^m)⊆V)
    (fresh : inner ℓ ⊆ V) (far : Disjoint T (boxAround 0 ((b*1024^m)*4^j))) :
    let H:=reach U (100*ℓ)
    let G:=wiredMeets U T
    let a:=(reachLaw V (100*ℓ)).real (occupiedSites V {z})
    |(siteLaw critical).real (occupiedSites U {z} ∩ G)-a*(siteLaw critical).real (H∩G)| ≤
      2*((circuitFailureFactor p c)^m+(1-c)^j)*diskProb (49*ℓ)*
        (siteLaw critical).real (H∩G) := by
  let n:=b*1024^m
  let F:=occupiedSites U {z}
  let H:=reach U (100*ℓ)
  let G:=wiredMeets U T
  let B:=project (exteriorCoordinates U n) ⁻¹' exteriorBoxRead U n T
  let a:=(reachLaw V (100*ℓ)).real (occupiedSites V {z})
  let μ:=siteLaw critical
  have fr (A:Set Site) : SiteLocal U (occupiedSites U A) := by
    intro w v eq
    change (∀x∈A,x∈wired U w) ↔ _
    rw [wired_local eq]
    rfl
  have fu : IsUpperSet F := by
    intro w v e h x hx
    obtain ⟨y,ny,path⟩:=h x hx
    exact ⟨y,ny,path.mono (union_subset_union_left _ (open_sites_mono_for_shield e))⟩
  have hr : SiteLocal U H := by
    intro w v eq
    change (∃x∈wired U w,euclideanRadius x≤100*ℓ) ↔ _
    rw [wired_local eq];rfl
  have sub : boxAround (0:Site) n⊆U := fun x hx=> inU
    ((show latticeDist 0 x≤n from hx).trans (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ 4 (by decide))))
  have hb : B⊆G := wired_record_implies_original U T n
  have P:=remote_site_reference_domain rs search env lp minB target near u v sub inV (exteriorBoxRead U n T)
  have f:=screened_joint search u.1 buffer inU far u.1 (fr {z}) fu
  have h:=screened_joint search u.1 buffer inU far u.1 hr (reach_upper U (100*ℓ))
  have fact := circuitFailureFactor_bounds rs search
  have E := unscreen (u:=μ.real (F∩G)) (v:=μ.real (H∩G)) (u':=μ.real (F∩B)) (v':=μ.real (H∩B))
    (a:=a) (D:=diskProb (49*ℓ)) (e:=(1-c)^j)
    (k:=(circuitFailureFactor p c)^m*diskProb (49*ℓ)) (pow_nonneg (sub_nonneg.mpr search.le_one) _)
    small_error measureReal_nonneg measureReal_nonneg (reference_short_arm lp v fresh near)
    (mul_nonneg (pow_nonneg fact.1.le _) measureReal_nonneg)
    (measureReal_mono (inter_subset_inter_right _ hb) (measure_ne_top _ _))
    (measureReal_mono (inter_subset_inter_right _ hb) (measure_ne_top _ _)) f h P
  change |μ.real (F∩G)-a*μ.real (H∩G)|≤_
  convert E using 1; ring

#print axioms uncensored_wired_response
end KiwiLean.R404.GPSOccupation
end
