import KiwiLean.R404.HexLayer
import KiwiLean.R404.SwitchSectors
import KiwiLean.R404.Dec23DefectDyadicPrice

/-! # Clipping the four shell arms at their last visits to the inner hexagon -/
namespace KiwiLean.R404.Triangular.Switch
open Set Function ArmMenger Pivotal

theorem radius_box (x : Site) : latticeDist 0 x ≤ hexRad x := by
  rw [latticeDist,sub_zero]
  exact le_max_left _ _

theorem radius_step {x y : Site} (e : adjacent x y) : hexRad x ≤ hexRad y + 1 := by
  unfold adjacent at e
  unfold hexRad
  rcases e with e|e|e <;> simp only [abs_eq_max_neg] at e <;> omega

theorem radius_one {x : Site} (e : adjacent 0 x) : hexRad x = 1 := by
  unfold adjacent at e
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,add_zero,abs_eq_max_neg] at e
  unfold hexRad
  omega

theorem clip {U : Set Site} {p y : Site} (w : Walk U p y)
    (low : hexRad p ≤ 12) (high : 12 < hexRad y) :
    ∃ z, hexRad z = 12 ∧ z ∈ U ∧ Walk (U ∩ {q | q = z ∨ 12 < hexRad q}) z y := by
  rcases w.symm.stay_or_first_exit (D := {q | 12 < hexRad q}) high with h|⟨u,v,hu,e,hv,hout⟩
  · exact (low.not_gt h.target_mem.2).elim
  have up : 12 < hexRad u := hu.target_mem.2
  have down : ¬ 12 < hexRad v := hout
  have eq : hexRad v = 12 := by have := radius_step e; omega
  have sub : U ∩ {q | 12 < hexRad q} ⊆ U ∩ {q | q = v ∨ 12 < hexRad q} :=
    fun _ h => ⟨h.1,Or.inr h.2⟩
  exact ⟨v,eq,hv,((Walk.mono sub hu).tail e ⟨hv,Or.inl rfl⟩).symm⟩

abbrev Ix := Fin 2 ⊕ Fin 2
def dye : Ix → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem balanced_dye (e : Fin 4 ≃ Ix) : Balanced (dye ∘ e) := by
  intro b
  have pair : ∃ i j : Ix, i ≠ j ∧ dye i = b ∧ dye j = b := by
    cases b
    · exact ⟨.inr 0,.inr 1,by decide,rfl,rfl⟩
    · exact ⟨.inl 0,.inl 1,by decide,rfl,rfl⟩
  obtain ⟨i,j,ne,a,c⟩ := pair
  exact ⟨e.symm i,e.symm j,e.symm.injective.ne ne,by simpa using a,by simpa using c⟩

structure Tail (R : ℕ) (ω : Config) where
  col : Fin 4 → Bool
  both : Balanced col
  region : Fin 4 → Set Site
  disjoint : Pairwise (Disjoint on region)
  inside : ∀ i, region i ⊆ shell R
  pure : ∀ i, ∀ x ∈ region i, ω x = col i
  src : Fin 4 → Site
  radius : ∀ i, hexRad (src i) = 12
  contact : ∀ i, ∀ q ∈ region i, hexRad q ≤ 12 → q = src i
  path : ∀ i, ∃ t, latticeDist 0 t = R ∧ Walk (region i) (src i) t

theorem clipped {ω : Config} {s R : ℕ} (hs : s ≤ 3) (hr : 12 < R)
    (h : shellArms 2 ω 0 s R) : Nonempty (Tail R ω) := by
  obtain ⟨A⟩ := h
  have small (i : Ix) : hexRad (A.source i) ≤ 12 := by
    have le : latticeDist 0 (A.source i) ≤ 3 := (show latticeDist _ _ ≤ _ from A.starts i).trans hs
    rw [latticeDist,sub_zero,siteRadius] at le
    unfold hexRad
    omega
  have large (i : Ix) : 12 < hexRad (A.target i) :=
    hr.trans_le ((A.ends i).ge.trans (radius_box _))
  choose z rad mem path using fun i => clip (A.walk i) (small i) (large i)
  let e : Fin 4 ≃ Ix := Fintype.equivOfCardEq (by simp [Ix])
  refine ⟨⟨dye ∘ e,balanced_dye e,fun i => A.region (e i) ∩ {q | q = z (e i) ∨ 12 < hexRad q},
    fun _ _ ne => (A.disjoint (e.injective.ne ne)).mono inter_subset_left inter_subset_left,
    ?_,?_,z ∘ e,fun _ => rad _,?_,fun i => ⟨_,A.ends (e i),path (e i)⟩⟩⟩
  · intro i q hq
    refine ⟨(A.colored _ hq.1).2,?_⟩
    rintro (eq : q = 0)
    have hz : hexRad q = 0 := by rw [eq]; rfl
    rcases hq.2 with he|he
    · exact (by have := rad (e i); rw [← he] at this; omega)
    · omega
  · intro i q hq
    have hc := (A.colored _ hq.1).1.1
    change ω q = dye (e i)
    generalize e i = j at hc ⊢
    cases j <;> exact hc
  · intro i q hq le
    exact hq.2.resolve_right le.not_gt

end KiwiLean.R404.Triangular.Switch
