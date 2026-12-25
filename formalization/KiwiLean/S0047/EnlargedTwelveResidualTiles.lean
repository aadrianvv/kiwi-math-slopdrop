import KiwiLean.S0047.EnlargedTwelveResidualProfiles

/-! A five-slot certificate for the marked-band argument. The five
active columns have base length three. Two inactive columns at each end
give four clear positions on each side. The two sixes in the lower
envelope pay for the separate reserved columns of lengths three and two. -/
namespace KiwiLean.S0047.TwelveResidual

def fiveSlots (a b c d e : ℕ) : List (ℕ × ℕ) :=
  [(3,0),(1,0),(3,2*a),(3,2*b),(3,2*c),(3,2*d),(3,2*e),(3,0),(1,0)]

def rigidShape (r : ℕ) (μ : YoungDiagram) : Prop :=
  ∃ a b c q, (r,a,b,c,q) ∈ residualHeaders ∧
    μ.transpose.rowLens = [a,b,c,q,10,10,10,10,10,10,10]

def certified (μ : YoungDiagram) (r : ℕ) (ps : List (ℕ × ℕ)) (l lo : List ℕ) : Prop :=
  (ps.map Prod.fst).sum = 23 ∧ (ps.map Prod.snd).sum = 2*r ∧
  (ps.map (fun p => p.1+p.2)).sum = 23+2*r ∧
  (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ 3 ∧ (p.2 ≠ 0 → p.1 = 3) ∧ Even p.2) ∧
  (ps.map Prod.snd).countP (fun n => decide (0<n)) ≤ 8 ∧
  ((3+3)::(4+2)::l).Perm lo ∧
  (∀ j (h : j < lo.length), lo[j] ≤ μ.colLen j) ∧
  (let body := ps.map (fun p => p.1+p.2)
   (List.range (body.sum+1)).all fun i =>
     decide (body.countP (fun n => decide (i<n)) ≤
       (3::4::l).countP (fun n => decide (i<n)))) = true

private theorem allot {a b c d e r : ℕ}
    (H : r ≤ capacity a + capacity b + capacity c + capacity d + capacity e) :
    ∃ x y z u v, x+y+z+u+v=r ∧ x≤capacity a ∧ y≤capacity b ∧ z≤capacity c ∧
      u≤capacity d ∧ v≤capacity e := by
  refine ⟨min r (capacity a), min (r-capacity a) (capacity b),
    min (r-capacity a-capacity b) (capacity c),
    min (r-capacity a-capacity b-capacity c) (capacity d),
    r-capacity a-capacity b-capacity c-capacity d, ?_⟩
  omega

private theorem fit_counts {l t : List ℕ} (H : List.Forall₂ (· ≤ ·) l t) (i : ℕ) :
    l.countP (fun n => decide (i<n)) ≤ t.countP (fun n => decide (i<n)) := by
  induction H with
  | nil => simp
  | cons h _ ih =>
    simp only [List.countP_cons,decide_eq_true_eq]
    split_ifs <;> omega

private theorem build (μ : YoungDiagram) {a b c d e r : ℕ}
    (A : a = μ.colLen 0) (B : b = μ.colLen 1) (C : c = μ.colLen 2)
    (D : d = μ.colLen 3) (E : e = μ.colLen 4)
    (H : r ≤ capacity a + capacity b + capacity c + capacity d + capacity e)
    (F : 6 ≤ μ.colLen 5) (G : 6 ≤ μ.colLen 6) (I : 3 ≤ μ.colLen 7)
    (J : 1 ≤ μ.colLen 8) :
    ∃ x y z u v l lo, certified μ r (fiveSlots x y z u v) l lo := by
  obtain ⟨x,y,z,u,v,total,hx,hy,hz,hu,hv⟩ := allot H
  refine ⟨x,y,z,u,v,[a,b,c,d,e,3,1],[a,b,c,d,e,6,6,3,1],rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [fiveSlots,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · simp only [fiveSlots,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  · rintro p hp
    simp only [fiveSlots,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num
  · simp only [fiveSlots,List.map_cons,List.map_nil,List.countP_cons,List.countP_nil,
      decide_eq_true_eq,lt_self_iff_false,ite_false]
    split_ifs <;> omega
  · exact (List.perm_append_comm (l₁ := [6,6]) (l₂ := [a,b,c,d,e])).append_right [3,1]
  · intro j hj
    change j < 9 at hj
    interval_cases j <;> simp only [List.getElem_cons_zero,List.getElem_cons_succ] <;> omega
  · apply List.all_eq_true.mpr
    intro i _
    apply decide_eq_true
    have big := F.trans (μ.colLen_anti 4 5 (by decide))
    have ab := μ.colLen_anti 0 1 (by decide)
    have bc := μ.colLen_anti 1 2 (by decide)
    have cd := μ.colLen_anti 2 3 (by decide)
    have de := μ.colLen_anti 3 4 (by decide)
    unfold capacity at hx hy hz hu hv
    apply fit_counts
    simp only [fiveSlots,List.map_cons,List.map_nil]
    repeat' first | apply List.Forall₂.cons | exact List.Forall₂.nil | omega

theorem tiles_or_rigid (μ : YoungDiagram) (r : ℕ) (upper : r ≤ 20)
    (area : μ.card = 78 + 2*r) (cut : μ.rowLen 0 + μ.rowLen 1 ≤ 22)
    (head : μ.colLen 0 + μ.colLen 1 + μ.colLen 2 + μ.colLen 3 ≤ 2*r+19)
    (lo : 9 ≤ μ.colLen 3) (hi : μ.colLen 3 ≤ 12) :
    (∃ x y z u v l lower, certified μ r (fiveSlots x y z u v) l lower) ∨ rigidShape r μ := by
  obtain ⟨H,F,G,I,J⟩ | ⟨v,mass,hdr⟩ := five_capacity μ r upper area cut head lo hi
  · exact Or.inl (build μ rfl rfl rfl rfl rfl H F G I J)
  · exact Or.inr ⟨_,_,_,_,hdr,saturated_columns μ cut v (by omega)⟩

#print axioms tiles_or_rigid
end KiwiLean.S0047.TwelveResidual
