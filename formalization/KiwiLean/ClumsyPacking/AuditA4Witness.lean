import KiwiLean.ClumsyPacking.AuditA4LCode

namespace KiwiLean.AuditA4
open scoped BigOperators

variable {k : ℕ} (hk : 0<k)

abbrev singlePalette (_ : Unit) : Shape k := ellShape hk
abbrev codeK := ellCode (armA k) (armB k)

def ellPacking (k : ℕ) : Set (Unit×Point) := {a | (codeK (k:=k)) a.2=0}

theorem ell_packing : infinitePacking (singlePalette hk) (ellPacking k) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro w hw hx
  obtain ⟨p,hp,E⟩ := Finset.mem_map.mp hw
  obtain ⟨q,hq,H⟩ := Finset.mem_map.mp hx
  have HE : a.2+p=b.2+q := E.trans H.symm
  have ha' : codeK (k:=k) a.2=0 := ha
  have hb' : codeK (k:=k) b.2=0 := hb
  have hC := congrArg (codeK (k:=k)) HE
  rw [map_add,map_add,ha',hb',zero_add,zero_add] at hC
  have hEq := ellCode_injOn (armA k) (armB k) hp hq hC
  rw [hEq] at HE
  exact hab (Prod.ext (Subsingleton.elim _ _) (add_right_cancel HE))

theorem ell_maximal : infiniteMaximal (singlePalette hk) (ellPacking k) := by
  intro c x
  obtain ⟨p,hp,q,hq,hC⟩ := ellCode_difference_surj (armA k) (armB k) (codeK (k:=k) x)
  let a := ((),x+q-p)
  refine ⟨a,?_,mem_hitAnchors.mpr ⟨p,hp,q,hq,?_⟩⟩
  · change codeK (k:=k) (x+q-p)=0
    rw [map_sub,map_add]
    change codeK (k:=k) p-codeK (k:=k) q=codeK (k:=k) x at hC
    rw [←hC,sub_add_cancel,sub_self]
  · change x+q-p+p=x+q
    abel

def occupiedCodes (k : ℕ) : Finset (ZMod (ellMod (armA k) (armB k))) :=
  (ell (armA k) (armB k)).image (codeK (k:=k))

theorem occupiedCodes_card (hk : 0<k) : (occupiedCodes k).card=k := by
  unfold occupiedCodes
  rw [Finset.card_image_of_injOn (ellCode_injOn (armA k) (armB k)),ell_card,arm_sum hk]

theorem ell_occupied_iff (x : Point) :
    x∈occupiedPlane (singlePalette hk) (ellPacking k) ↔ codeK (k:=k) x∈occupiedCodes k := by
  constructor
  · rintro ⟨a,ha,hX⟩
    obtain ⟨p,hp,H⟩ := Finset.mem_map.mp hX
    refine Finset.mem_image.mpr ⟨p,hp,?_⟩
    have H' := congrArg (codeK (k:=k)) H
    change codeK (k:=k) (a.2+p)=_ at H'
    rw [map_add,show codeK (k:=k) a.2=0 from ha,zero_add] at H'
    exact H'
  · intro hx
    obtain ⟨p,hp,H⟩ := Finset.mem_image.mp hx
    refine ⟨((),x-p),?_,Finset.mem_map.mpr ⟨p,hp,?_⟩⟩
    · change codeK (k:=k) (x-p)=0
      rw [map_sub,H,sub_self]
    · exact sub_add_cancel _ _

#print axioms ell_packing
#print axioms ell_maximal
#print axioms ell_occupied_iff
end KiwiLean.AuditA4
