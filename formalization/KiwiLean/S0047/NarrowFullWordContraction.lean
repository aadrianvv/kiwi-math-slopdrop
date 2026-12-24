import KiwiLean.S0047.NarrowOpenDot
import KiwiLean.S0047.NarrowColumnSlots
/-! Unconditional strict positivity of the existing actual integral model's projected
word determinant. All off-support words and inadmissible global contents are removed
by proved identities rather than an assumed orbit noncancellation. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset Matrix Slonim
open scoped BigOperators Classical
variable {K:Type*} [Fintype K] [DecidableEq K] {d j:ℕ} (a r:K→ℕ)

omit [Fintype K] [DecidableEq K] in
theorem merged_matrix_entries (φ:Fin (d+j)→ℝ) (f:ColWord a d) (v:ColWord r j) (k):
    φ ∘ mergedWord a r f v k=Fin.append (φ ∘ Fin.castAdd j ∘ f k) ((φ∘upperCode d)∘v k):=by
  funext i;induction i using Fin.addCases with
  | left i=>simp [mergedWord,Function.comp_def,Fin.append_left]
  | right i=>simp [mergedWord,Function.comp_def,Fin.append_right]

theorem whole_word_flag_positive (φ:Fin (d+j)→ℝ) (hφ:StrictMono φ) (f:ColWord a d)
    (hf:∀k,StrictMono (f k)) (b:Fin j→ℕ) (u₀:TopFamily r b) (hu:∀k,Function.Injective (u₀.val k)):
    0<∑w:ColWord (fun k=>a k+r k) (d+j),
      if ∀c,totalTopCount (fun k=>a k+r k) w c=slotDemand a f b c then
        wordWeight a r (φ∘upperCode d) f w*(∏k,(vandermonde (φ∘w k)).det) else 0:=by
  rw [content_projection_sum a r (φ∘upperCode d) f b (fun w=>∏k,(vandermonde (φ∘w k)).det)]
  simp_rw [merged_matrix_entries]
  refine content_projected_column_positive _ _ b _ _ (hφ.injective.comp (upperCode_injective d j)) ?_ ?_ u₀ hu
  · intro k i l h;apply hφ;exact hf k h
  · intro k i c;apply hφ
    change (f k i).val<d+(Fin.rev c).val
    have :=(f k i).isLt;omega

theorem actual_integral_flag_positive (F:K→Finset (Fin d)) (U:K→Finset (Fin j)) (b:Fin j→ℕ)
    (margin:∀c,(univ.filter (fun k=>c∈U k)).card=b c) (φ:Fin (d+j)→ℝ) (h:StrictMono φ):
    let a:=fun k=>(F k).card
    let r:=fun k=>(U k).card
    let f:=fun k=>slotColor (F k)
    0<∑w:ColWord (fun k=>a k+r k) (d+j),
      if ∀c,totalTopCount (fun k=>a k+r k) w c=slotDemand a f b c then
        wordWeight a r (φ∘upperCode d) f w*(∏k,(vandermonde (φ∘w k)).det) else 0:=by
  dsimp only
  obtain ⟨u,mono,H⟩:=genuine_content U b margin
  exact whole_word_flag_positive _ _ φ h _ (fun k=>slot_mono _) _ ⟨u,H⟩ (fun k=>(mono k).injective)

#print axioms whole_word_flag_positive
#print axioms actual_integral_flag_positive
end
end KiwiLean.S0047.NarrowGate
