import KiwiLean.R412.SearchTerminalCarrierHost
import KiwiLean.R412.PrintGaps

/-! The original rendered path and toll list are order-preserving
under all finite carrier bijections, including repeated piece names. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Frame
variable {X X' E E' F F' A A' : Type} [DecidableEq F] [DecidableEq F']
variable (i : X≃X') (j : E≃E') (h : F≃F') (k : A≃A')

theorem findPiece_map (piece : E→F) (g : F) (r : List E) :
    (r.map j).find? (fun e=>h (piece (j.symm e))=h g)=(r.find? (fun e=>piece e=g)).map j := by
  induction r with
  | nil=>rfl
  | cons e r ih=>
    simp [List.find?]

theorem render_rename (r : List E) (piece : E→F) (src dst : F→X⊕A)
    (internal : E→Bool) (d : X→X→ℕ) (n : ℕ) (order : E→List X) :
    render (r.map j) (h∘piece∘j.symm) ((i.sumCongr k)∘src∘h.symm)
      ((i.sumCongr k)∘dst∘h.symm) (internal∘j.symm)
      (fun x y=>d (i.symm x) (i.symm y)) n (fun e=>(order (j.symm e)).map i)=
      ((render r piece src dst internal d n order).rename (i.sumCongr k)).reedge h := by
  unfold render reedge rename
  congr 1
  · funext g
    obtain ⟨g,rfl⟩:=h.surjective g
    simp only [Function.comp_def,Equiv.symm_apply_apply,findPiece_map]
    cases he:r.find? (fun e=>piece e=g) with
    | none=>rfl
    | some e=>by_cases H:internal e <;> simp [H,List.map_map,Function.comp_def]
  · funext g u v
    obtain ⟨g,rfl⟩:=h.surjective g
    obtain ⟨u,rfl⟩:=(i.sumCongr k).surjective u
    obtain ⟨v,rfl⟩:=(i.sumCongr k).surjective v
    simp only [Function.comp_def,Equiv.symm_apply_apply,findPiece_map]
    cases r.find? (fun e=>piece e=g) with
    | none=>rfl
    | some e=>cases u <;> cases v <;> simp

#print axioms render_rename
end KiwiLean.R412.Routing.Frame
