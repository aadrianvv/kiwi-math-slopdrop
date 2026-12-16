import KiwiLean.R412.SeamTags

/-!
# R412 §3: a graph ball sees at most one seam

Pass from flagged edges to all vertices using source geodesics.
If any two tags in a ball differ then every vertex is assigned one
of the two labels incident with one seam, within an explicitly bounded
distance of its mark. All other seams miss the ball's tested collars.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Markers

variable {X E B : Type*} {G : SimpleGraph X} {D R : ℝ} {a x y : X}

theorem shortest_within (h : G.Connected) (hx : gd G a x ≤ R) :
    ∃ p : G.Walk a x, ∀ u ∈ p.support, gd G a u ≤ R := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a x
  refine ⟨p,fun u hu => ?_⟩
  have he : (p.length : ℝ) = gd G a x := by rw [hp]; rfl
  have hn : 0 ≤ gd G u x := by unfold gd; positivity
  linarith [support_dist p hu]

private theorem walk_pairs (w : G.Walk x y) (tag : X → B) (P : B → Prop)
    (ht : ∀ u ∈ w.support, ∀ v ∈ w.support, G.Adj u v →
      tag u = tag v ∨ (P (tag u) ∧ P (tag v))) :
    tag x = tag y ∨ (P (tag x) ∧ P (tag y)) := by
  induction w with
  | nil => exact .inl rfl
  | @cons u v z huv q ih =>
    rw [SimpleGraph.Walk.support_cons] at ht
    have hu := ht u (by simp) v (List.mem_cons_of_mem u q.start_mem_support) huv
    have hv := ih (fun r hr s hs => ht r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs))
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact .inl (hu.trans hv)
    · exact .inr ⟨hu.symm ▸ hv.1,hv.2⟩
    · exact .inr ⟨hu.1,hv ▸ hu.2⟩
    · exact .inr ⟨hu.1,hv.2⟩

namespace Measurements

variable (M : Measurements X E B) {tag : X → B}

theorem ball_tags (h : G.Connected) (ht : M.Passes G D tag)
    (hsep : ∀ e f, e ≠ f → 2*(R+100*D) < gd G (M.mark e) (M.mark f)) (a : X) :
    (∀ x, gd G a x ≤ R → tag x = tag a) ∨
    ∃ e, (∀ x, gd G a x ≤ R → ∃ s, tag x = M.sides e s) ∧
      (∀ x, gd G a x ≤ R → gd G (M.mark e) x ≤ 2*R+100*D) ∧
      (∀ f x, gd G a x ≤ R → M.collar G D f x → f = e) := by
  by_cases hn : ∀ x, gd G a x ≤ R → tag x = tag a
  · exact .inl hn
  push Not at hn
  obtain ⟨y,hy,hy'⟩ := hn
  obtain ⟨p,hp⟩ := shortest_within h hy
  have hnear (f : E) (x : X) (hx : gd G a x ≤ R) (hf : M.collar G D f x) :
      gd G (M.mark f) a ≤ R + 100*D := by
    unfold collar at hf
    linarith [gd_sym G a x,gd_tri h (M.mark f) x a]
  have hex : ∃ e, gd G (M.mark e) a ≤ R + 100*D := by
    by_contra he
    have hh := walk_pairs p tag (fun _ => False) fun u hu v _ huv =>
      .inl ((ht u v huv).1 fun ⟨f,hf⟩ => he ⟨f,hnear f u (hp u hu) hf.1⟩)
    exact hy' (hh.resolve_right (fun k => k.1)).symm
  obtain ⟨e,he⟩ := hex
  have honly (f : E) (x : X) (hx : gd G a x ≤ R) (hf : M.collar G D f x) : f = e := by
    by_contra hne
    linarith [hsep f e hne,hnear f x hx hf,gd_sym G (M.mark e) a,
      gd_tri h (M.mark f) a (M.mark e)]
  let P (b : B) : Prop := ∃ s, b = M.sides e s
  have hpair (x : X) (hx : gd G a x ≤ R) : tag a = tag x ∨ (P (tag a) ∧ P (tag x)) := by
    obtain ⟨q,hq⟩ := shortest_within h hx
    apply walk_pairs q tag P
    intro u hu v _ huv
    by_cases hF : ∃ f, M.flag G D f u v
    · obtain ⟨f,hf⟩ := hF
      have hh := honly f u (hq u hu) hf.1
      subst f
      obtain ⟨hu',hv'⟩ := (ht u v huv).2 e hf
      exact .inr ⟨⟨_,hu'⟩,⟨_,hv'⟩⟩
    exact .inl ((ht u v huv).1 hF)
  have ha := ((hpair y hy).resolve_left (Ne.symm hy')).1
  refine .inr ⟨e,?_,?_,honly⟩
  · intro x hx
    change P (tag x)
    rcases hpair x hx with hh|hh
    · rw [← hh]
      exact ha
    exact hh.2
  · intro x hx
    linarith [gd_tri h (M.mark e) a x]

end Measurements
end KiwiLean.R412.Markers
