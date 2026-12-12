module

public import KiwiLean.SpeyerP2bcSupport.P2cRankSixNumbering

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure KiwiLean.Speyer Matroid Set
open scoped Classical ENat BigOperators
variable {E : Type} [Fintype E]

noncomputable def localRank (M : Matroid E) (f : Fin 11↪E) (m : ℕ) : BitVec 4 :=
  BitVec.ofNat 4 ((zRank M (selected11 f m)).toNat)

theorem localRank_toNat (M : Matroid E) (f : Fin 11↪E) (m : ℕ) :
    (localRank M f m).toNat=(zRank M (selected11 f m)).toNat := by
  have H := ENat.toNat_le_toNat (M.eRk_le_encard (selected11 f m))
    (Set.toFinite (selected11 f m)).encard_lt_top.ne
  change (zRank M (selected11 f m)).toNat≤(selected11 f m).ncard at H
  rw [selected11_ncard] at H
  have K : (mask11 m).card≤11 := by simpa using Finset.card_le_univ (mask11 m)
  simp only [localRank,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  change _<16
  omega

theorem localRank_bound (M : Matroid E) (f : Fin 11↪E) (m : ℕ)
    (hr : M.eRank.toNat=6) (hg : Set.range f⊆M.E) :
    (localRank M f m).toNat≤6 := by
  rw [localRank_toNat]
  have h := zRank_mono M ((Set.image_subset_range _ _).trans hg : selected11 f m⊆M.E)
  change zRank M (selected11 f m)≤ zRank M M.E at h
  rw [show zRank M M.E=6 by simp [zRank,eRk_ground,hr]] at h
  omega

theorem localRank_eq {M : Matroid E} {f : Fin 11↪E} {m k : ℕ}
    (hk : k<16) (h : zRank M (selected11 f m)=k) :
    localRank M f m=BitVec.ofNat 4 k := by
  apply BitVec.eq_of_toNat_eq
  rw [localRank_toNat,h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by exact hk)]
  simp

theorem localRank_mono (M : Matroid E) (f : Fin 11↪E) {s t : ℕ} (h : mask11 s⊆mask11 t) :
    localRank M f s≤ localRank M f t := by
  rw [BitVec.le_def,localRank_toNat,localRank_toNat]
  exact Int.toNat_le_toNat (zRank_mono M (selected11_subset f h))

theorem localRank_addone (M : Matroid E) (f : Fin 11↪E) {s t : ℕ} (i : Fin 11)
    (ht : mask11 t=insert i (mask11 s)) (hr : M.eRank.toNat=6) (hg : Set.range f⊆M.E) :
    localRank M f t≤ localRank M f s+1 := by
  have H : selected11 f t=insert (f i) (selected11 f s) := by
    simp only [selected11,ht,Finset.coe_insert,Set.image_insert_eq]
  have hRank := ENat.toNat_le_toNat (M.eRk_insert_le_add_one (f i) (selected11 f s))
    (by
      have K := (M.eRk_le_encard (selected11 f s)).trans_lt (Set.toFinite (selected11 f s)).encard_lt_top
      exact (ENat.add_lt_top.mpr ⟨K,by simp⟩).ne)
  rw [ENat.toNat_add (by
    exact ((M.eRk_le_encard (selected11 f s)).trans_lt (Set.toFinite (selected11 f s)).encard_lt_top).ne)
    (by simp)] at hRank
  have ht' : (zRank M (selected11 f t)).toNat≤(zRank M (selected11 f s)).toNat+1 := by
    rw [H]
    exact hRank
  have hb := localRank_bound M f s hr hg
  rw [BitVec.le_def,BitVec.toNat_add_of_lt (by change (localRank M f s).toNat+1<16; omega),
    localRank_toNat,localRank_toNat]
  exact ht'

theorem localRank_submod (M : Matroid E) (f : Fin 11↪E) {s t i u : ℕ}
    (hi : mask11 s∩mask11 t=mask11 i) (hu : mask11 s∪mask11 t=mask11 u)
    (hr : M.eRank.toNat=6) (hg : Set.range f⊆M.E) :
    localRank M f i+localRank M f u≤ localRank M f s+localRank M f t := by
  have b (x : ℕ) := localRank_bound M f x hr hg
  rw [BitVec.le_def,BitVec.toNat_add_of_lt (by change _<16; have := b i; have := b u; omega),
    BitVec.toNat_add_of_lt (by change _<16; have := b s; have := b t; omega),
    localRank_toNat,localRank_toNat,localRank_toNat,localRank_toNat]
  have H := zRank_submod M (selected11 f s) (selected11 f t)
  rw [selected11_inter f hi,selected11_union f hu] at H
  have z (x : ℕ) : 0≤ zRank M (selected11 f x) := Int.natCast_nonneg _
  have := z i; have := z u; have := z s; have := z t
  omega

theorem localRank_indep (M : Matroid E) (f : Fin 11↪E) {s k : ℕ}
    (h : M.Indep (selected11 f s)) (hk : (mask11 s).card=k) (hsmall : k<16) :
    localRank M f s=BitVec.ofNat 4 k := by
  apply localRank_eq hsmall
  rw [zRank_eq_zCard_of_basis h.isBasis_self,zCard_ncard,selected11_ncard,hk]

theorem localRank_circuit (M : Matroid E) (f : Fin 11↪E) {s k : ℕ}
    (h : M.IsCircuit (selected11 f s)) (hk : (mask11 s).card=k+1) (hsmall : k<16) :
    localRank M f s=BitVec.ofNat 4 k := by
  apply localRank_eq hsmall
  have H := circuit_zRank_add_one h
  rw [zCard_ncard,selected11_ncard,hk] at H
  omega

theorem localRank_dep (M : Matroid E) (f : Fin 11↪E) {s k : ℕ}
    (h : M.Dep (selected11 f s)) (hk : (mask11 s).card=k+1) (hk₀ : k<16) :
    localRank M f s≤ BitVec.ofNat 4 k := by
  have H := h.eRk_lt_encard
  have hh : (selected11 f s).encard≠⊤ := (Set.toFinite _).encard_lt_top.ne
  have hn : (M.eRk (selected11 f s)).toNat<(selected11 f s).encard.toNat := by
    rw [←ENat.natCast_toNat_eq_self.mpr (ne_top_of_lt H),←ENat.natCast_toNat_eq_self.mpr hh] at H
    exact_mod_cast H
  change (zRank M (selected11 f s)).toNat<(selected11 f s).ncard at hn
  rw [selected11_ncard,hk] at hn
  rw [BitVec.le_def,localRank_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by exact hk₀)]
  omega

#print axioms localRank_submod
end KiwiLean.Speyer.Structure.Cells
