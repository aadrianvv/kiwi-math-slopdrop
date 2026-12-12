module

public import KiwiLean.SpeyerP2bcSupport.P2cElevenQuotientPairs
public import KiwiLean.SpeyerP2bcSupport.P2cEqualShoreRank
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Polynomial Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

def FiveShore.reverse {M : Matroid E} {C : Set E} {a b : E} (s : FiveShore M C {a,b}) :
    FiveShore M C {b,a} where
  S := s.S
  sc := s.sc
  card := s.card
  short := by rw [pair_comm b a]; exact s.short
  long := by rw [pair_comm b a]; exact s.long
  all := by rw [pair_comm b a]; exact s.all

set_option maxHeartbeats 1500000 in
theorem no_short_eleven_pure (M : Matroid E) (hm : CircuitConnected M)
    (hMax : ∀ C,M.IsCircuit C→C.ncard≤5) (P : ElevenCircuitPattern M) : False := by
  obtain ⟨left,right,rule⟩ := eleven_quotient_controls P
  obtain ⟨a,b,c,hab,hac,hbc,hA⟩ := Set.ncard_eq_three.mp P.Acard
  obtain ⟨d,e,f,hde,hdf,hef,hB⟩ := Set.ncard_eq_three.mp P.Bcard
  have ab : ({a,b}:Set E)⊆P.A := by rw [hA]; simp [insert_subset_iff]
  have ac : ({a,c}:Set E)⊆P.A := by rw [hA]; simp [insert_subset_iff]
  have bc : ({b,c}:Set E)⊆P.A := by rw [hA]; simp
  have de : ({d,e}:Set E)⊆P.B := by rw [hB]; simp [insert_subset_iff]
  have df : ({d,f}:Set E)⊆P.B := by rw [hB]; simp [insert_subset_iff]
  have cap : ∀ J,M.IsCircuit J→J.ncard≤ P.C.ncard := by simpa only [P.Ccard] using hMax
  have hShort (J : Set E) (hJ : (M ／ P.C).IsCircuit J) : J.ncard≤2 :=
    longest_short_circuit_contract_bound M hm P.Ccir cap P.Ccard.le hJ
  have mkA {u v : E} (sub : ({u,v}:Set E)⊆P.A) (ne : u≠v) : Nonempty (FiveShore M P.C {u,v}) :=
    fiveShore_exists P.Ccir (left.2 u (sub (by simp)) v (sub (by simp)) ne)
      (P.Aind.subset sub) cap P.Ccard (ncard_pair ne)
  have mkB {u v : E} (sub : ({u,v}:Set E)⊆P.B) (ne : u≠v) : Nonempty (FiveShore M P.C {u,v}) :=
    fiveShore_exists P.Ccir (right.2 u (sub (by simp)) v (sub (by simp)) ne)
      (P.Bind.subset sub) cap P.Ccard (ncard_pair ne)
  obtain ⟨p⟩ := mkA ab hab
  obtain ⟨q⟩ := mkA ac hac
  obtain ⟨r⟩ := mkA bc hbc
  obtain ⟨s⟩ := mkB de hde
  obtain ⟨t⟩ := mkB df hdf
  have pq : p.S≠q.S := equal_two_short_shores_impossible P.Ccir P.Ccard hab hac hbc
    (hA ▸ P.Aind) (hA ▸ P.CA) (hA ▸ P.Arank) p q
  have eA₁ : P.A={b,a,c} := by rw [hA]; ext i; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have eA₂ : P.A={c,a,b} := by rw [hA]; ext i; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have pr : p.S≠r.S := equal_two_short_shores_impossible P.Ccir P.Ccard hab.symm hbc hac
    (eA₁ ▸ P.Aind) (eA₁ ▸ P.CA) (eA₁ ▸ P.Arank) p.reverse r
  have qr : q.S≠r.S := equal_two_short_shores_impossible P.Ccir P.Ccard hac.symm hbc.symm hab
    (eA₂ ▸ P.Aind) (eA₂ ▸ P.CA) (eA₂ ▸ P.Arank) q.reverse r.reverse
  have st : s.S≠t.S := equal_two_short_shores_impossible P.Ccir P.Ccard hde hdf hef
    (hB ▸ P.Bind) (hB ▸ P.CB) (hB ▸ P.Brank) s t
  let L : Fin 3→Set E := ![p.S,q.S,r.S]
  let R : Fin 2→Set E := ![s.S,t.S]
  have Ls : ∀ i,L i⊆P.C := by intro i; fin_cases i <;> first | exact p.sc | exact q.sc | exact r.sc
  have Rs : ∀ i,R i⊆P.C := by intro i; fin_cases i <;> first | exact s.sc | exact t.sc
  have Lc : ∀ i,(L i).ncard=2 := by intro i; fin_cases i <;> first | exact p.card | exact q.card | exact r.card
  have Rc : ∀ i,(R i).ncard=2 := by intro i; fin_cases i <;> first | exact s.card | exact t.card
  have Li : Function.Injective L := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact False.elim (pq h)
      | exact False.elim (pq h.symm)
      | exact False.elim (pr h)
      | exact False.elim (pr h.symm)
      | exact False.elim (qr h)
      | exact False.elim (qr h.symm)
  have Ri : Function.Injective R := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (st h) | exact False.elim (st h.symm)
  have side {D F : Set E} (ad : D⊆P.A) (bf : F⊆P.B) (d2 : D.ncard=2) (f2 : F.ncard=2)
      (p : FiveShore M P.C D) (q : FiveShore M P.C F) (ne : p.S≠q.S) :
      Disjoint p.S q.S := by
    by_contra h
    exact overlapping_five_shores_contradiction M p q P.Ccard d2 f2
      (P.CA.mono_right ad) (P.CB.mono_right bf) (P.AB.mono ad bf) hMax hShort
      (fun x hx=> left.1 x (ad hx)) (fun y hy=> right.1 y (bf hy))
      (fun x hx y hy=> rule x (ad hx) y (bf hy)) ne (not_disjoint_iff_nonempty_inter.mp h)
  apply three_two_shores_force_cross_overlap P.Ccard L R Ls Rs Lc Rc Li Ri
  intro i j h
  fin_cases i <;> fin_cases j
  · exact side ab de (ncard_pair hab) (ncard_pair hde) p s h
  · exact side ab df (ncard_pair hab) (ncard_pair hdf) p t h
  · exact side ac de (ncard_pair hac) (ncard_pair hde) q s h
  · exact side ac df (ncard_pair hac) (ncard_pair hdf) q t h
  · exact side bc de (ncard_pair hbc) (ncard_pair hde) r s h
  · exact side bc df (ncard_pair hbc) (ncard_pair hdf) r t h

theorem rank_six_long_circuit_pure : RankSixLongCircuit E := by
  intro M hm h2 hr hd
  have hN : 4 ≤ M.E.ncard := by
    have H := rank_corank_ground_card M
    have R : 5 ≤ M✶.eRank.toNat := hd.trans (min_le_right _ _)
    omega
  by_contra! h
  have hMax (C : Set E) (hC : M.IsCircuit C) : C.ncard ≤ 5 := by
    have H := h C hC
    omega
  obtain ⟨P⟩ := rank_six_short_circuit_eleven_reduction M hm h2 hN hr hMax
  exact no_short_eleven_pure M hm hMax P

#print axioms rank_six_long_circuit_pure
end KiwiLean.Speyer.Structure.Cells
