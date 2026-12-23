import KiwiLean.S0047.NarrowContentOrbit
import KiwiLean.S0047.NarrowHookPacking
import KiwiLean.S0047.NarrowGeometricRouting
/-! The integer flow gives a genuinely nonzero alternating-column contraction for
the single globally prescribed top content, with an explicit positive real
evaluation. Both fixed and moving row entries are physical colour codes. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset Matrix Slonim
open scoped Classical BigOperators

def flagLetter {d:ℕ} (i:Fin d):ℝ:=(i.val:ℝ)+1
def topLetter (d:ℕ) {j:ℕ} (i:Fin j):ℝ:=(d:ℝ)+(j:ℝ)-(i.val:ℝ)+1

theorem top_letter_injective (d j:ℕ):Function.Injective (topLetter d (j:=j)):=by
  intro i l eq;apply Fin.ext;unfold topLetter at eq;exact_mod_cast (show (i.val:ℝ)=l.val by linarith)

theorem physical_content_positive {j k:ℕ} (μ:YoungDiagram) (h:j.choose 2<μ.colLen 0)
    (P:Fin (μ.colLen 0)→Finset (Fin j)) (Q:Fin (μ.colLen 0)→Finset (Fin k)) (m:ℕ)
    (margin:∀i,(univ.filter (fun c=>i∈P c)).card=m-i.val):
    let U:=fun c=>(P c).card
    let B:=fun c=>(fixedColors h Q c).card
    let f:=fun c=>flagLetter ∘ slotColor (fixedColors h Q c)
    0<∑v:TopFamily U (fun i:Fin j=>m-i.val),(∏c,∏i,(topLetter (j+k) (v.val c i))^i.val)*
      (∏c,(vandermonde (Fin.append (f c:Fin (B c)→ℝ) (topLetter (j+k) ∘ v.val c))).det):=by
  dsimp only
  obtain ⟨w,mono,content⟩:=genuine_content P (fun i=>m-i.val) margin
  let seed:TopFamily (fun c=>(P c).card) (fun i=>m-i.val):=⟨w,content⟩
  apply content_projected_column_positive _ _ _ _ _ (top_letter_injective _ _) _ _ seed (fun c=>(mono c).injective)
  · intro c a b e
    have I: (slotColor (fixedColors h Q c) a).val<(slotColor (fixedColors h Q c) b).val:=slot_mono _ e
    change _+1< _+1
    exact_mod_cast Nat.add_lt_add_right I 1
  · intro c i a
    have I: (slotColor (fixedColors h Q c) i).val < j+k := (slotColor (fixedColors h Q c) i).isLt
    have A:=a.isLt
    dsimp [Function.comp_def,flagLetter,topLetter]
    have I' : ((slotColor (fixedColors h Q c) i).val:ℝ) < ((j+k:ℕ):ℝ) := by exact_mod_cast I
    have A' : (a.val:ℝ) < (j:ℝ) := by exact_mod_cast A
    linarith

#print axioms physical_content_positive
end
end KiwiLean.S0047.NarrowGate
