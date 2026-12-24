import KiwiLean.R404.Dec24GPSRemoteCircleError
import KiwiLean.R404.Dec24GPSRecenteredDiskDomain

/-! A whole distant coarse box meets the wired cluster or not. One
open shield simultaneously insulates *every* site in that box: its
error price is independent of the number of sites or of the mesh. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal Classical

def wiredMeets (U T : Set Site) : Set Config := {ω | ∃ z∈T, z∈wired U ω}
def exteriorBoxRead (U : Set Site) (a : ℕ) (T : Set Site) : Set (exteriorCoordinates U a → Bool) :=
  {g | (fun s=>if h:s∈exteriorCoordinates U a then g ⟨s,h⟩ else false)∈wiredMeets U T}

theorem wired_record_implies_original (U T : Set Site) (a : ℕ) :
    project (exteriorCoordinates U a) ⁻¹' exteriorBoxRead U a T ⊆ wiredMeets U T := by
  rintro ω ⟨z,zt,v,nv,walk⟩
  refine ⟨z,zt,v,nv,walk.mono ?_⟩
  intro s h
  rcases h with h|h
  · left
    change (if h:s∈exteriorCoordinates U a then project _ ω ⟨s,h⟩ else false)=true at h
    split at h
    · exact h
    · contradiction
  · exact Or.inr h

private theorem coarseShield {U T : Set Site} {ω : Config} (a : ℕ) (C : LatticeCycle)
    (room : C.inside 0 ⊆ U) (covers : boxAround 0 a ⊆ C.inside 0) (white : C.vertices ⊆ openSites ω)
    (far : Disjoint T (C.inside 0)) :
    ω ∈ wiredMeets U T ↔ project (exteriorCoordinates U a) ω ∈ exteriorBoxRead U a T := by
  refine ⟨?_,fun h=>wired_record_implies_original U T a h⟩
  rintro ⟨z,zt,wire⟩
  let f : Config := fun x=>if x∈boxAround 0 a then false else ω x
  let D:=exteriorCoordinates U a
  let g : Config := fun x=>if hx:x∈D then project D ω ⟨x,hx⟩ else false
  have inF := (outside_wired_under_open_circuit C (v:=f) room white
    (fun s hs=>by simp [f,show s∉boxAround 0 a from fun h=>hs (covers h)]) (disjoint_left.mp far zt)).mp wire
  have eqs : wired U f = wired U g := wired_local (by
    intro x xu
    by_cases small : x∈boxAround 0 a
    · simp [f,g,D,exteriorCoordinates,small]
    · have h : x∈D:=⟨xu,small⟩
      simp [f,g,h,small,project])
  exact ⟨z,zt,eqs ▸ inF⟩

theorem missed_coarse_box_needs_all_failures {U T : Set Site} {a m : ℕ} (a0 : 20≤a)
    (room : boxAround 0 (a*4^m) ⊆ U) (far : Disjoint T (boxAround 0 (a*4^m))) :
    wiredMeets U T \ (project (exteriorCoordinates U a) ⁻¹' exteriorBoxRead U a T) ⊆ noShield a m := by
  intro ω h
  have every (j) (hj : j<m) : ω ∉ trialSuccess (a*4^(j+1)) := by
    rintro ⟨C,white⟩
    let t:=a*4^(j+1)
    have cut : t≤a*4^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)
    have grow : a≤a*4^j := le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ 4 (by decide))
    have small : a≤t/4 := by dsimp [t];rw [pow_succ,←Nat.mul_assoc];omega
    have large : 20≤t := by omega
    have upper : C.inside ⊆ boxAround 0 (a*4^m) := fun z hz=>
      (show latticeDist 0 z≤t from C.inside_subset_box hz).trans cut
    have lower : boxAround 0 a ⊆ C.inside := fun z hz=>C.inner_box_inside large
      ((show latticeDist 0 z≤a from hz).trans small)
    exact h.2 ((coarseShield a C.val (upper.trans room) lower white (far.mono_right upper)).mp h.1)
  clear h far room
  induction m with
  | zero=>exact mem_univ _
  | succ m ih=>exact ⟨ih (fun j hj=>every j (Nat.lt_succ_of_lt hj)),every m (Nat.lt_succ_self m)⟩

theorem shielded_coarse_box_error {c : ℝ} (rs : AnnularSearchRSW c) {U T : Set Site} {a m : ℕ}
    (a0 : 20≤a) (room : boxAround 0 (a*4^m) ⊆ U) (far : Disjoint T (boxAround 0 (a*4^m)))
    {A : Set Site} (finite : A.Finite) {E : Set Config} (loc : SiteLocal A E)
    (sep : Disjoint A (shieldingSites a m)) :
    (siteLaw critical).real (E ∩ (wiredMeets U T \ (project (exteriorCoordinates U a) ⁻¹' exteriorBoxRead U a T)))
    ≤ (siteLaw critical).real E*(1-c)^m := by
  have h := missed_coarse_box_needs_all_failures a0 room far
  have P := local_independent finite ((finite_boxAround 0 _).subset sdiff_subset) sep
    (fun w v e => loc (ω:=w) (ν:=v) e)
    (fun w v e => noShield_local (show 0<a by omega) m (ω:=w) (ν:=v) e)
  have pair : (siteLaw critical).real (E∩noShield a m) =
      (siteLaw critical).real E*(siteLaw critical).real (noShield a m) :=
    (congrArg ENNReal.toReal P).trans ENNReal.toReal_mul
  exact ((measureReal_mono (inter_subset_inter_right _ h) (measure_ne_top _ _)).trans_eq pair).trans
    (mul_le_mul_of_nonneg_left (noShield_price rs a0 m) measureReal_nonneg)

#print axioms shielded_coarse_box_error
end KiwiLean.R404.GPSOccupation
end
