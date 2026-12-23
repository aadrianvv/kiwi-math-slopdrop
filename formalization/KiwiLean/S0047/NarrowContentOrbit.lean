import KiwiLean.S0047.NarrowColumnCertificate
/-! All-column permutations act on the literal single fixed-content type. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open Matrix Finset
open scoped Classical
variable {K : Type*} [Fintype K] [DecidableEq K] {d : ℕ}
def totalTopCount (r : K→ℕ) (u : ∀ k,Fin (r k)→Fin d) (c : Fin d) : ℕ := ∑ k,∑ i,if u k i=c then 1 else 0
abbrev TopFamily (r : K→ℕ) (b : Fin d→ℕ) := {u : ∀ k,Fin (r k)→Fin d // ∀ c,totalTopCount r u c=b c}
omit [DecidableEq K] in
lemma totalTopCount_move (r : K→ℕ) (u : ∀ k,Fin (r k)→Fin d) (g : ∀ k,Equiv.Perm (Fin (r k))) (c) :
    totalTopCount r (fun k=>u k ∘ g k) c=totalTopCount r u c := by
  apply Finset.sum_congr rfl; intro k _; exact Equiv.sum_comp (g k) (fun i=>if u k i=c then (1:ℕ) else 0)
def moveTop (r : K→ℕ) (b : Fin d→ℕ) (g : ∀ k,Equiv.Perm (Fin (r k))) : Equiv.Perm (TopFamily r b) where
  toFun u := ⟨fun k=>u.val k ∘ g k,fun c => (totalTopCount_move r u.val g c).trans (u.property c)⟩
  invFun u := ⟨fun k=>u.val k ∘ (g k).symm,fun c => (totalTopCount_move r u.val (fun k=>(g k).symm) c).trans (u.property c)⟩
  left_inv u := by apply Subtype.ext; funext k i; simp
  right_inv u := by apply Subtype.ext; funext k i; simp

theorem content_projected_column_positive (a r : K→ℕ) (b : Fin d→ℕ) (A : Fin d→ℝ) (f : ∀ k,Fin (a k)→ℝ)
    (hA : Function.Injective A) (hf : ∀ k,StrictMono (f k)) (hsep : ∀ k i c,f k i<A c)
    (u₀ : TopFamily r b) (hu : ∀ k,Function.Injective (u₀.val k)) :
    0<∑ u : TopFamily r b,(∏ k,∏ i,(A (u.val k i))^i.val)*(∏ k,(vandermonde (Fin.append (f k) (A ∘ u.val k))).det) := by
  apply positive_column_certificate a r f (fun u k=>A ∘ u.val k) (moveTop r b) (fun _ _ _=>rfl) hf (fun _ k i _=>hsep k i _) u₀
  exact fun k=>hA.comp (hu k)
#print axioms content_projected_column_positive
end
end KiwiLean.S0047.Slonim
