import KiwiLean.R404.TriangularShortcutAnnularTests

/-! R404 SHORTCUTS §2. Explicit floor grid, covering counting, and
union bound for all bad detours in a fixed box; no independence or
pre-existing probability of a shortcut failure is assumed. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def shortcutGridIndex (s : ℕ) (x : Site) : Site := (x.1/s,x.2/s)

def shortcutGridCenter (s : ℕ) (i : Site) : Site := ((s : ℤ)*i.1,(s : ℤ)*i.2)

theorem shortcutGridCenter_close {s : ℕ} (hs : 0 < s) (x : Site) :
    latticeDist (shortcutGridCenter s (shortcutGridIndex s x)) x ≤ s := by
  have H (a : ℤ) : (a-(s : ℤ)*(a/(s : ℤ))).natAbs ≤ s := by
    have e : a-(s : ℤ)*(a/(s : ℤ)) = a%(s : ℤ) := by
      have hh := Int.emod_add_ediv_mul a (s : ℤ)
      rw [mul_comm (a/(s : ℤ))] at hh
      linarith only [hh]
    rw [e]
    have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
    have hr : ((a%(s : ℤ)).natAbs : ℤ) ≤ (s : ℤ) := by
      rw [Int.natAbs_of_nonneg (Int.emod_nonneg _ hs'.ne')]
      exact (Int.emod_lt_of_pos a hs').le
    exact_mod_cast hr
  change max (x.1-(s : ℤ)*(x.1/(s : ℤ))).natAbs (x.2-(s : ℤ)*(x.2/(s : ℤ))).natAbs ≤ s
  exact max_le (H x.1) (H x.2)

private theorem div_bounds_in_box {B s : ℕ} (hs : 0 < s) {a : ℤ}
    (h : -(B:ℤ) ≤ a ∧ a ≤ (B:ℤ)) :
    -((B/s+1 : ℕ):ℤ) ≤ a/(s : ℤ) ∧ a/(s : ℤ) ≤ ((B/s+1 : ℕ):ℤ) := by
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  have hBound : B < (B/s+1)*s := by
    calc
      _ = B%s+(B/s)*s := (Nat.mod_add_div' ..).symm
      _ < s+(B/s)*s := Nat.add_lt_add_right (Nat.mod_lt B hs) _
      _ = _ := by ring
  have hBound' : (B : ℤ) < ((B/s+1 : ℕ) : ℤ)*(s : ℤ) := by exact_mod_cast hBound
  refine ⟨(Int.le_ediv_iff_mul_le hs').mpr ?_,?_⟩
  · rw [neg_mul]
    linarith only [h.1,hBound']
  · apply (Int.ediv_le_ediv hs' h.2).trans
    rw [← Int.natCast_ediv]
    exact_mod_cast (Nat.le_succ (B/s))

theorem shortcutGridIndex_mem_box {B s : ℕ} (hs : 0 < s) {x : Site} (hx : x ∈ boxAround 0 B) :
    shortcutGridIndex s x ∈ boxAround 0 (B/s+1) := by
  rw [boxAround_eq_prod] at hx ⊢
  simp only [mem_prod,mem_Icc,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,shortcutGridIndex] at hx ⊢
  exact ⟨div_bounds_in_box hs hx.1,div_bounds_in_box hs hx.2⟩

/-- Some simple open path inside the testing window has two close
visits around x, stretches far on either side and in between, and
cannot be shortened inside the box about x. Only x, not the whole
path, is required to be in the box of size B here, strengthening
the probability estimate. -/
def badShortcutEvent (B s t T : ℕ) : Set Config :=
  {ω | ∃ (a b : Site) (p : latticeWalkGraph.Walk a b) (k m l : ℕ),
    p.IsPath ∧ (∀ z ∈ p.support, z ∈ openSites ω) ∧
    0 < k ∧ k < m ∧ m < l ∧ l < p.length ∧
    p.getVert k ∈ boxAround 0 B ∧ p.getVert l ∈ boxAround (p.getVert k) s ∧
    p.getVert 0 ∉ boxAround (p.getVert k) (t+s) ∧
    p.getVert p.length ∉ boxAround (p.getVert k) (t+s) ∧
    p.getVert m ∉ boxAround (p.getVert k) (t+s) ∧
    ¬Walk (openSites ω ∩ boxAround (p.getVert k) (T+s)) (p.getVert k) (p.getVert l)}

theorem badShortcut_subset_sixArms_grid {B s t T : ℕ}
    (hs : 0 < s) (hst : 2*s+1 < t) (htT : t+1 ≤ T) :
    badShortcutEvent B s t T ⊆ ⋃ i : boxAround 0 (B/s+1),
      {ω | AnnularShortcutSixArms ω (shortcutGridCenter s i.val) (2*s+1) t} := by
  rintro ω ⟨a,b,p,k,m,l,hPath,hOpen,hk,hkm,hml,hl,hBox,hNear,hA,hB,hM,hNo⟩
  let x := p.getVert k
  let i : boxAround 0 (B/s+1) := ⟨shortcutGridIndex s x,shortcutGridIndex_mem_box hs hBox⟩
  let c := shortcutGridCenter s i.val
  have hcx : latticeDist c x ≤ s := shortcutGridCenter_close hs x
  have hxc : latticeDist x c ≤ s := by rwa [latticeDist_comm]
  have hx : x ∈ boxAround c (2*s) := hcx.trans (by omega)
  have hxy : latticeDist x (p.getVert l) ≤ s := hNear
  have hy : p.getVert l ∈ boxAround c (2*s) :=
    (latticeDist_triangle c x (p.getVert l)).trans (by have H := Nat.add_le_add hcx hxy; omega)
  have hFar {z : Site} (H : z ∉ boxAround x (t+s)) : z ∉ boxAround c t := by
    intro hz
    exact H ((latticeDist_triangle x c z).trans (by have H := Nat.add_le_add hxc hz; omega))
  have hNo' : ¬Walk (openSites ω ∩ boxAround c T) x (p.getVert l) := by
    intro hw
    apply hNo
    exact hw.mono (inter_subset_inter Subset.rfl (fun z hz =>
      (latticeDist_triangle x c z).trans (by have H := Nat.add_le_add hxc hz; omega)))
  exact mem_iUnion.mpr ⟨i,annularShortcutSixArms_of_sixArms hst
    (sixArms_of_unshortened_detour p hPath hOpen hk hkm hml hl hst.le htT hx hy
      (hFar hA) (hFar hB) (hFar hM) hNo')⟩

theorem measureReal_badShortcut_le_cover {B s t T : ℕ}
    (p : Set.Icc (0 : ℝ) 1) (hs : 0 < s) (hst : 2*s+1 < t) (htT : t+1 ≤ T) {q : ℝ}
    (hProb : ∀ i : boxAround 0 (B/s+1),
      (siteLaw p).real {ω | AnnularShortcutSixArms ω (shortcutGridCenter s i.val) (2*s+1) t} ≤ q) :
    (siteLaw p).real (badShortcutEvent B s t T) ≤ (((2*(B/s+1)+1 : ℕ) : ℝ)^2)*q := by
  let _ : Fintype (boxAround 0 (B/s+1)) := (finite_boxAround 0 _).fintype
  let E (i : boxAround 0 (B/s+1)) :=
    {ω | AnnularShortcutSixArms ω (shortcutGridCenter s i.val) (2*s+1) t}
  have hCard : Fintype.card (boxAround 0 (B/s+1)) = (2*(B/s+1)+1)^2 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,ncard_boxAround]
  calc
    _ ≤ (siteLaw p).real (⋃ i, E i) := measureReal_mono (badShortcut_subset_sixArms_grid hs hst htT)
    _ ≤ ∑ i, (siteLaw p).real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : boxAround 0 (B/s+1), q := Finset.sum_le_sum (fun i _ => hProb i)
    _ = _ := by simp [hCard]

#print axioms badShortcut_subset_sixArms_grid
#print axioms measureReal_badShortcut_le_cover

end KiwiLean.R404.Triangular
