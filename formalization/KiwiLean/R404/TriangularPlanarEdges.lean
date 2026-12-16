import KiwiLean.R404.TriangularPaths

/-! R404: straight unit edges of the actual triangular lattice cannot
meet without sharing a site. In the chosen lattice basis a linear
coordinate map sends the three directions to horizontal, vertical and
unit southeast diagonals. This checks the vertex-contact assertion
used in the manuscript's planar contour arguments; Jordan separation
and selection of enclosing contours are separate. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

inductive UnitDir where
  | east | north | southeast
  deriving DecidableEq

def unitStep : UnitDir → Site
  | .east => (1,0)
  | .north => (0,1)
  | .southeast => (1,-1)

theorem sub_eq_one_or_neg_one {a b : ℤ} (h : |a-b| = 1) :
    a-b = 1 ∨ a-b = -1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h.le
  have hne : a-b ≠ 0 := by
    intro hz
    rw [hz,abs_zero] at h
    omega
  omega

theorem adjacent_has_unit_orientation {x y : Site} (h : adjacent x y) :
    ∃ d, y = x+unitStep d ∨ x = y+unitStep d := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rcases sub_eq_one_or_neg_one h₁ with hp | hm
    · exact ⟨.east,Or.inl (Prod.ext (by change y.1 = x.1+1; omega) (by simpa [unitStep] using h₂))⟩
    · exact ⟨.east,Or.inr (Prod.ext (by change x.1 = y.1+1; omega) (by simpa [unitStep] using h₂.symm))⟩
  · rcases sub_eq_one_or_neg_one h₂ with hp | hm
    · exact ⟨.north,Or.inl (Prod.ext (by simpa [unitStep] using h₁) (by change y.2 = x.2+1; omega))⟩
    · exact ⟨.north,Or.inr (Prod.ext (by simpa [unitStep] using h₁.symm) (by change x.2 = y.2+1; omega))⟩
  · rcases sub_eq_one_or_neg_one h₂ with hp | hm
    · exact ⟨.southeast,Or.inl (Prod.ext (by change y.1 = x.1+1; omega) (by change y.2 = x.2+(-1); omega))⟩
    · exact ⟨.southeast,Or.inr (Prod.ext (by change x.1 = y.1+1; omega) (by change x.2 = y.2+(-1); omega))⟩

abbrev Plane := ℝ × ℝ

def sitePoint (x : Site) : Plane := (x.1,x.2)

theorem sitePoint_injective : Function.Injective sitePoint := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (a.1 : ℝ) = b.1 at h₁
  change (a.2 : ℝ) = b.2 at h₂
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

def edgePoint (x y : Site) (t : ℝ) : Plane :=
  ((x.1 : ℝ)+t*((y.1 : ℝ)-x.1), (x.2 : ℝ)+t*((y.2 : ℝ)-x.2))

def edgeImage (x y : Site) : Set Plane :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, z = edgePoint x y t}

theorem edgeImage_symm (x y : Site) : edgeImage x y = edgeImage y x := by
  have he (a b : Site) (t : ℝ) : edgePoint a b t = edgePoint b a (1-t) := by
    apply Prod.ext <;> simp only [edgePoint] <;> ring
  ext z
  exact ⟨fun ⟨t,ht,hz⟩ => ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,hz.trans (he x y t)⟩,
    fun ⟨t,ht,hz⟩ => ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,hz.trans (he y x t)⟩⟩

def unitPoint (x : Site) (d : UnitDir) (t : ℝ) : Plane :=
  ((x.1 : ℝ)+t*((unitStep d).1 : ℝ),(x.2 : ℝ)+t*((unitStep d).2 : ℝ))

theorem edgePoint_unit (x : Site) (d : UnitDir) (t : ℝ) :
    edgePoint x (x+unitStep d) t = unitPoint x d t := by
  apply Prod.ext <;> simp only [edgePoint,unitPoint,Prod.fst_add,Prod.snd_add,Int.cast_add] <;> ring

def parallelCoord {A : Type*} (d : UnitDir) (x : A × A) : A :=
  match d with
  | .north => x.2
  | _ => x.1

def transverseCoord {A : Type*} [Add A] (d : UnitDir) (x : A × A) : A :=
  match d with
  | .east => x.2
  | .north => x.1
  | .southeast => x.1+x.2

theorem parallelCoord_sitePoint (d : UnitDir) (x : Site) :
    parallelCoord d (sitePoint x) = ((parallelCoord d x : ℤ) : ℝ) := by cases d <;> rfl

theorem transverseCoord_sitePoint (d : UnitDir) (x : Site) :
    transverseCoord d (sitePoint x) = ((transverseCoord d x : ℤ) : ℝ) := by
  cases d <;> simp [transverseCoord,sitePoint]

theorem parallelCoord_unitPoint (d : UnitDir) (x : Site) (t : ℝ) :
    parallelCoord d (unitPoint x d t) = ((parallelCoord d x : ℤ) : ℝ)+t := by
  cases d <;> norm_num [parallelCoord,unitPoint,unitStep]

theorem transverseCoord_unitPoint (d e : UnitDir) (x : Site) (t : ℝ) :
    transverseCoord d (unitPoint x e t) =
      ((transverseCoord d x : ℤ) : ℝ) + ((transverseCoord d (unitStep e) : ℤ) : ℝ)*t := by
  cases d <;> simp only [transverseCoord,unitPoint,Int.cast_add] <;> ring

theorem transverseCoord_unitStep_self (d : UnitDir) :
    transverseCoord d (unitStep d) = 0 := by cases d <;> decide

theorem transverseCoord_unitStep_of_ne {d e : UnitDir} (h : d ≠ e) :
    transverseCoord d (unitStep e) = 1 ∨ transverseCoord d (unitStep e) = -1 := by
  cases d <;> cases e <;> first | exact (h rfl).elim | decide

theorem coords_determine_site (d : UnitDir) {x y : Site}
    (h₁ : parallelCoord d x = parallelCoord d y)
    (h₂ : transverseCoord d x = transverseCoord d y) : x = y := by
  cases d <;> simp [parallelCoord,transverseCoord] at h₁ h₂ <;>
    exact Prod.ext (by omega) (by omega)

theorem parallelCoord_add_unit (d : UnitDir) (x : Site) :
    parallelCoord d (x+unitStep d) = parallelCoord d x + 1 := by
  cases d <;> rfl

theorem transverseCoord_add_unit (d : UnitDir) (x : Site) :
    transverseCoord d (x+unitStep d) = transverseCoord d x := by
  cases d <;> simp [transverseCoord,unitStep,add_assoc,add_comm,add_left_comm]

theorem unit_parameter_of_integer {a b : ℤ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (a : ℝ)+t = b) : t = 0 ∨ t = 1 := by
  have h₁ : a ≤ b := by exact_mod_cast (show (a : ℝ) ≤ b by linarith [ht.1])
  have h₂ : b ≤ a+1 := by exact_mod_cast (show (b : ℝ) ≤ (a : ℝ)+1 by linarith [ht.2])
  have he : b = a ∨ b = a+1 := by omega
  rcases he with he | he
  · exact Or.inl (by rw [he] at h; linarith)
  · exact Or.inr (by rw [he,Int.cast_add,Int.cast_one] at h; linarith)

theorem unitPoint_endpoints (x : Site) (d : UnitDir) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    ∃ a ∈ ({x,x+unitStep d} : Set Site), unitPoint x d t = sitePoint a := by
  rcases ht with rfl | rfl
  · exact ⟨x,by simp,by simp [unitPoint,sitePoint]⟩
  · exact ⟨x+unitStep d,by simp,by simp [unitPoint,sitePoint,Int.cast_add]⟩

theorem unit_edges_meet_at_site (x y : Site) (d e : UnitDir) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : unitPoint x d t = unitPoint y e s) :
    (({x,x+unitStep d} : Set Site) ∩ {y,y+unitStep e}).Nonempty := by
  by_cases hd : d = e
  · subst e
    have hc := congrArg (transverseCoord d) h
    simp only [transverseCoord_unitPoint,transverseCoord_unitStep_self,Int.cast_zero,zero_mul,add_zero] at hc
    have hi : transverseCoord d x = transverseCoord d y := by exact_mod_cast hc
    have ha := congrArg (parallelCoord d) h
    simp only [parallelCoord_unitPoint] at ha
    have hl : parallelCoord d x ≤ parallelCoord d y + 1 := by
      exact_mod_cast (show ((parallelCoord d x : ℤ) : ℝ) ≤ ((parallelCoord d y : ℤ) : ℝ)+1 by linarith [ht.1,hs.2])
    have hh : parallelCoord d y ≤ parallelCoord d x + 1 := by
      exact_mod_cast (show ((parallelCoord d y : ℤ) : ℝ) ≤ ((parallelCoord d x : ℤ) : ℝ)+1 by linarith [hs.1,ht.2])
    have he : parallelCoord d x = parallelCoord d y ∨
        parallelCoord d x + 1 = parallelCoord d y ∨
        parallelCoord d y + 1 = parallelCoord d x := by omega
    rcases he with he | he | he
    · have hxy := coords_determine_site d he hi
      subst y
      exact ⟨x,by simp⟩
    · have hxy : x+unitStep d = y := coords_determine_site d
        (by rwa [parallelCoord_add_unit]) (by rwa [transverseCoord_add_unit])
      exact ⟨y,by simp [hxy]⟩
    · have hxy : y+unitStep d = x := coords_determine_site d
        (by rwa [parallelCoord_add_unit]) (by rw [transverseCoord_add_unit,hi])
      exact ⟨x,by simp [hxy]⟩
  · have hc := congrArg (transverseCoord e) h
    simp only [transverseCoord_unitPoint,transverseCoord_unitStep_self,Int.cast_zero,zero_mul,add_zero] at hc
    have hfirst : t = 0 ∨ t = 1 := by
      rcases transverseCoord_unitStep_of_ne (Ne.symm hd) with hp | hp
      · rw [hp,Int.cast_one,one_mul] at hc
        exact unit_parameter_of_integer ht hc
      · rw [hp,Int.cast_neg,Int.cast_one] at hc
        apply unit_parameter_of_integer (a := -transverseCoord e x) (b := -transverseCoord e y) ht
        push_cast
        linarith
    obtain ⟨a,ha,hA⟩ := unitPoint_endpoints x d hfirst
    have hh := congrArg (parallelCoord e) (h.symm.trans hA)
    rw [parallelCoord_unitPoint,parallelCoord_sitePoint] at hh
    obtain ⟨b,hb,hB⟩ := unitPoint_endpoints y e (unit_parameter_of_integer hs hh)
    have hab := sitePoint_injective (hA.symm.trans (h.trans hB))
    exact ⟨a,ha,hab.symm ▸ hb⟩

theorem adjacent_unit_image {x y : Site} (h : adjacent x y) :
    ∃ z d, ({x,y} : Set Site) = {z,z+unitStep d} ∧
      edgeImage x y = edgeImage z (z+unitStep d) := by
  obtain ⟨d,h | h⟩ := adjacent_has_unit_orientation h
  · subst y
    exact ⟨x,d,rfl,rfl⟩
  · subst x
    exact ⟨y,d,Set.pair_comm _ _,edgeImage_symm _ _⟩

/-- Two straight embedded triangular edges can make contact only at a
common vertex (or along the same edge). -/
theorem adjacent_edge_images_nonempty_implies_common_site {x x' y y' : Site}
    (hx : adjacent x x') (hy : adjacent y y')
    (h : (edgeImage x x' ∩ edgeImage y y').Nonempty) :
    (({x,x'} : Set Site) ∩ {y,y'}).Nonempty := by
  obtain ⟨a,d,ha,hae⟩ := adjacent_unit_image hx
  obtain ⟨b,e,hb,hbe⟩ := adjacent_unit_image hy
  rw [hae,hbe] at h
  obtain ⟨z,⟨t,ht,hzt⟩,⟨s,hs,hzs⟩⟩ := h
  rw [edgePoint_unit] at hzt hzs
  rw [ha,hb]
  exact unit_edges_meet_at_site a b d e ht hs (hzt.symm.trans hzs)

#print axioms adjacent_edge_images_nonempty_implies_common_site

end KiwiLean.R404.Triangular
