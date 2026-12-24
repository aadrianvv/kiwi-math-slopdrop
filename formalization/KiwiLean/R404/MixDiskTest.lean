import KiwiLean.R404.MixDiskSplice

/-! # Annular disk tests and their square splice approximation -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks
open KiwiLean.R398.Arm
open scoped Classical
variable {R : ℝ} {w u v : Config} {r b s t : ℕ}
variable {E : Set Config} {m : ℕ}

def annulus (R : ℝ) (s : ℕ) :=
  {u : Config | ∃ v, EqOn u v (boxAround 0 s)ᶜ ∧ v ∈ alternating (diskExit R)}

def diskLaw (R : ℝ) (s : ℕ) (E : Set Config) :=
  mass (annulus R s ∩ E) / mass (annulus R s)

def diskProbe (R : ℝ) (s t : ℕ) (E : Set Config) :=
  mass (annulus R s ∩ E) / charge s t

theorem annulus_zero (rp : 0 ≤ R) : annulus R 0 = alternating (diskExit R) := by
  ext w
  constructor
  · rintro ⟨v,h,hit⟩
    apply (reads_alternating rp (fun _ q => q) ?_).mpr hit
    intro x hx
    apply h
    intro e
    have low : latticeDist 0 x ≤ 0 := e
    simp only [latticeDist,sub_zero,siteRadius] at low
    exact hx.2 (Prod.ext (by change x.1 = 0;omega) (by change x.2 = 0;omega))
  exact fun hit => ⟨w,fun {_} _ => rfl,hit⟩

theorem annulus_reads (rp : 0 ≤ R) (s : ℕ) :
    ReadsColors ({x | euclideanRadius x < R+2} \ boxAround 0 s) (annulus R s) := by
  have move {a b : Config} (eq : EqOn a b ({x | euclideanRadius x < R+2} \ boxAround 0 s))
      (yes : a ∈ annulus R s) : b ∈ annulus R s := by
    obtain ⟨w,h,hit⟩ := yes
    let v : Config := fun x => if x ∈ boxAround 0 s then w x else b x
    refine ⟨v,fun x hx => (ite_eq_right (show x ∉ boxAround 0 s from hx)).symm,
      (reads_alternating rp (fun _ q => q) ?_).mp hit⟩
    intro x hx
    unfold v
    split
    · rfl
    rename_i out
    exact (h out).symm.trans (eq ⟨hx.1,out⟩)
  exact fun {_ _} h => ⟨move h,move h.symm⟩

theorem annulus_remote (rp : 0 ≤ R) (s : ℕ) : Remote s (annulus R s) :=
  ⟨_,(finite_euclideanDisk (R+2)).subset sdiff_subset,(annulus_reads rp s),fun _ h =>
    lt_of_not_ge h.2⟩

theorem annulus_crop (tp : 1 ≤ t) (near : 2*(t:ℝ) < R) (s : ℕ) :
    annulus R s ⊆ frozen 0 s t := by
  rintro w ⟨v,h,hit⟩
  exact ⟨v,fun _ e ne => (ne (h e).symm).elim,disk_root tp near hit⟩

theorem annulus_mono (R : ℝ) (sr : s ≤ r) : annulus R s ⊆ annulus R r := by
  rintro w ⟨v,h,hit⟩
  exact ⟨v,fun _ hx => h (fun y => hx (Nat.le_trans y sr)),hit⟩

theorem annulus_error (sr : s < r) (rm : r+1 < m) (mt : m < t) (near : 2*(t:ℝ) < R) :
    frozen 0 s t ∩ annulus R r ⊆ annulus R s ∪ wrong s r m t := by
  rintro w ⟨inside,outside⟩
  by_cases bad : w ∈ failure r m
  · exact Or.inr ⟨⟨crop le_rfl (by omega) (by omega) inside,bad⟩,crop (by omega) (by omega) le_rfl inside⟩
  obtain ⟨v,h,short⟩ := inside
  obtain ⟨z,f,long⟩ := outside
  have eq {x : Site} (hx : x ∉ boxAround 0 s) : v x = w x := by
    by_contra ne;exact Bool.false_ne_true (h x hx ne)
  have no : v ∉ failure r m := fun q => bad ((failure_reads r m (fun {_} hx => eq
    (fun y => hx.2 (Nat.le_trans y sr.le)))).mp q)
  have size : 2*((m:ℝ)+1) < R := by
    have low : (m:ℝ)+1 ≤ t := by exact_mod_cast mt
    linarith
  exact Or.inl ⟨v,fun {_} hx => (eq hx).symm,disk_splice rm size
    (fun {_} hx => (eq (fun y => hx (Nat.le_trans y sr.le))).trans (f hx))
    ⟨fun q => no (Or.inl q),fun q => no (Or.inr q)⟩
    (physical_mono (by omega) mt.le short) long⟩

theorem disk_approx {ε : ℝ} (sr : s < r) (rm : r+1 < m) (mt : m < t)
    (near : 2*(t:ℝ) < R) (pos : 0 < charge s t)
    (bd : mass (wrong s r m t) ≤ ε * charge s t) (E : Set Config) :
    diskProbe R s t E ≤ law s t (annulus R r ∩ E) ∧
      law s t (annulus R r ∩ E) ≤ diskProbe R s t E + ε := by
  constructor
  · exact div_le_div_of_nonneg_right (measureReal_mono (fun _ h =>
      ⟨annulus_crop (by omega) near _ h.1,annulus_mono _ sr.le h.1,h.2⟩)) pos.le
  have incl : frozen 0 s t ∩ (annulus R r ∩ E) ⊆ (annulus R s ∩ E) ∪ wrong s r m t :=
    fun _ h => (annulus_error sr rm mt near ⟨h.1,h.2.1⟩).imp_left fun a => ⟨a,h.2.2⟩
  have cut := (measureReal_mono (μ:=siteLaw half) incl).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl bd))
  apply (div_le_div_of_nonneg_right cut pos.le).trans
  rw [add_div,mul_div_cancel_right₀ _ pos.ne']
  exact le_rfl

#print axioms annulus_error
#print axioms disk_approx
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
