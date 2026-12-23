import KiwiLean.R412.SearchTapeLayerPorts
import KiwiLean.R412.SearchTapePatchValue
import KiwiLean.R412.SearchTapeAbsGap

/-! All prior/profile axes and every physical patch slot enter the new
distance. A finite polynomial product enumerates those slots, not a
powerset of guessed walls, winning labels or possible partitions. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact
variable {X J I:Type} {M:ℕ}

def slotGrid (xs:List X) (js:List J) (M:ℕ) : List (Slot X J M) :=
  js ×ˢ (List.finRange M ×ˢ (xs ×ˢ (List.finRange M ×ˢ xs)))

def axisGrid (xs:List X) (js:List J) (M:ℕ) : List (Option (Option (Slot X J M))) :=
  none::some none::(slotGrid xs js M).map (fun i=>some (some i))

theorem axisGrid_cover (xs:List X) (js:List J) (xall:∀x,x∈xs) (jall:∀j,j∈js)
    (k:Option (Option (Slot X J M))) : k∈axisGrid xs js M := by
  rcases k with _|(_|⟨j,q,r,p,y⟩)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(j,q,r,p,y),
    List.mem_product.mpr ⟨jall j,List.mem_product.mpr ⟨List.mem_finRange q,List.mem_product.mpr
      ⟨xall r,List.mem_product.mpr ⟨List.mem_finRange p,xall y⟩⟩⟩⟩,rfl⟩))

theorem axisGrid_count (xs:List X) (js:List J) (M:ℕ) : (axisGrid xs js M).length=
    js.length*(M*(xs.length*(M*xs.length)))+2 := by simp [axisGrid,slotGrid,List.length_product]

def partWord (old profile:X→X→Fraction×ℕ) (bump:Slot X J M→X→Fraction×ℕ)
    (x y:X) : Option (Option (Slot X J M))→Fraction×ℕ
  | none=>old x y
  | some none=>profile x y
  | some (some a)=>absoluteGap (bump a x) (bump a y)

def layerWord (xs:List X) (js:List J) (old profile:X→X→Fraction×ℕ)
    (bump:Slot X J M→X→Fraction×ℕ) (x y:X) :=
  let keys:=axisGrid xs js M
  let z:=extreme true (fun _=>(zeroTape,2)) (partWord old profile bump x y) keys
  (z.1,z.2+10*(keys.length+M+xs.length+js.length+1)^2+3)

theorem layerWord_read [Fintype X] [DecidableEq X] [Fintype J] (Q:Layer X J) (c:Colors X J M)
    (R:Weights I X) (z:X) (θ B s:ℚ) (xs:List X) (xx:∀x,x∈xs) (js:List J) (jj:∀j,j∈js)
    (old profile:X→X→Fraction×ℕ) (bump:Slot X J M→X→Fraction×ℕ)
    (O:∀x y,(old x y).1.valid ∧ (old x y).1.read=Q.previous x y)
    (P:∀x y,(profile x y).1.valid ∧ (profile x y).1.read=Q.profile x y)
    (D:∀i x,(bump i x).1.valid ∧ (bump i x).1.read=Q.bump c R z θ B s i x) (x y:X) :
    (layerWord xs js old profile bump x y).1.valid ∧
    (layerWord xs js old profile bump x y).1.read=Q.dist c R z θ B s x y := by
  let axes:=axisGrid xs js M;let f:=partWord old profile bump x y
  have E (i) : (f i).1.valid ∧ (f i).1.read=Q.part c R z θ B s i x y := by
    rcases i with _|(_|i)
    · exact O x y
    · exact P x y
    have H:=absoluteGap_spec (bump i x) (bump i y) (D i x).1 (D i y).1
    exact ⟨H.1,H.2.trans (by rw [(D i x).2,(D i y).2];rfl)⟩
  have mem (i) : i∈axes ↔ i∈(Finset.univ:Finset (Option (Option (Slot X J M)))) :=
    iff_of_true (axisGrid_cover xs js xx jj i) (Finset.mem_univ _)
  let d:=fun _ : Unit=>(zeroTape,2)
  have V:=extreme_holds true d f axes Fraction.valid zeroTape_ok.2.1 (fun i _=>⟨(E i).1,(E i).1⟩)
  have S:=extreme_high d f axes mem (fun i _=>(E i).1)
  rw [dite_eq_left Finset.univ_nonempty] at S
  have eq:(fun i=>(f i).1.read)=fun i=>Q.part c R z θ B s i x y:=funext fun i=>(E i).2
  rw [eq] at S;exact ⟨V,S⟩

#print axioms axisGrid_count
#print axioms layerWord_read
end KiwiLean.R412.BitWork
