import KiwiLean.ClumsyPacking.AuditA4ExactRate

namespace KiwiLean.AuditA4
open SimpleGraph

def horizontalArm (a : ℕ) : Finset Point :=
  (Finset.Icc 0 (a:ℤ)).map ⟨fun i => (i,0),fun _ _ h => congrArg Prod.fst h⟩

def verticalArm (b : ℕ) : Finset Point :=
  (Finset.Icc 1 (b:ℤ)).map ⟨fun j => (0,j),fun _ _ h => congrArg Prod.snd h⟩

def ell (a b : ℕ) := horizontalArm a ∪ verticalArm b

theorem mem_ell {a b : ℕ} {p : Point} :
    p∈ell a b ↔ ((0≤p.1 ∧ p.1≤(a:ℤ)) ∧ p.2=0) ∨ (p.1=0 ∧ 1≤p.2 ∧ p.2≤(b:ℤ)) := by
  rw [ell,Finset.mem_union]
  constructor
  · intro hm
    rcases hm with hm|hm
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hm
      exact Or.inl ⟨Finset.mem_Icc.mp hx,rfl⟩
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hm
      exact Or.inr ⟨rfl,(Finset.mem_Icc.mp hy).1,(Finset.mem_Icc.mp hy).2⟩
  · rintro (⟨hx,hy⟩|⟨hx,hy⟩)
    · exact Or.inl (Finset.mem_map.mpr ⟨p.1,Finset.mem_Icc.mpr hx,Prod.ext rfl hy.symm⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨p.2,Finset.mem_Icc.mpr hy,Prod.ext hx.symm rfl⟩)

theorem ell_hor (a b i : ℕ) (h : i≤a) : ((i:ℤ),0)∈ell a b :=
  mem_ell.mpr (Or.inl ⟨⟨by positivity,by change (i:ℤ)≤a; exact_mod_cast h⟩,rfl⟩)

theorem ell_ver (a b j : ℕ) (h : j≤b) : (0,(j:ℤ))∈ell a b := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · exact ell_hor a b 0 (by omega)
  · exact mem_ell.mpr (Or.inr ⟨rfl,by omega,by change (j:ℤ)≤b; exact_mod_cast h⟩)

theorem ell_card (a b : ℕ) : (ell a b).card=a+b+1 := by
  have H : Disjoint (horizontalArm a) (verticalArm b) := by
    apply Finset.disjoint_left.mpr
    intro x h g
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
    obtain ⟨j,hj,hf⟩ := Finset.mem_map.mp g
    have H := congrArg Prod.snd (he.trans hf.symm)
    change (0:ℤ)=j at H
    exact (by have HH := (Finset.mem_Icc.mp hj).1; omega)
  rw [ell,Finset.card_union_of_disjoint H]
  simp [horizontalArm,verticalArm,Int.card_Icc]
  omega

theorem ell_connected (a b : ℕ) : (cellGraph (ell a b)).Connected := by
  let o : ↥(ell a b) := ⟨0,ell_hor a b 0 (by omega)⟩
  have HX (n : ℕ) (hn : n≤a) :
      (cellGraph (ell a b)).Reachable o ⟨((n:ℤ),0),ell_hor a b n hn⟩ := by
    induction n with
    | zero => exact ⟨Walk.nil⟩
    | succ n ih =>
      have hn' : n≤a := by omega
      refine (ih hn').trans (SimpleGraph.Adj.reachable ?_)
      change unitStep ((((n+1:ℕ):ℤ),0)-((n:ℤ),0))
      left
      apply Prod.ext <;> simp [east]
  have HY (n : ℕ) (hn : n≤b) :
      (cellGraph (ell a b)).Reachable o ⟨(0,(n:ℤ)),ell_ver a b n hn⟩ := by
    induction n with
    | zero => exact ⟨Walk.nil⟩
    | succ n ih =>
      have hn' : n≤b := by omega
      refine (ih hn').trans (SimpleGraph.Adj.reachable ?_)
      change unitStep ((0,((n+1:ℕ):ℤ))-(0,(n:ℤ)))
      right; left
      apply Prod.ext <;> simp [north]
  have H (p : ↥(ell a b)) : (cellGraph (ell a b)).Reachable o p := by
    rcases mem_ell.mp p.prop with ⟨⟨h₁,h₂⟩,h₃⟩|⟨h₁,h₂,h₃⟩
    · have HE := Int.toNat_of_nonneg h₁
      have hh : p.val.1.toNat≤a := by omega
      convert HX p.val.1.toNat hh using 1
      exact Subtype.ext (Prod.ext HE.symm h₃)
    · have HE := Int.toNat_of_nonneg (show 0≤p.val.2 by omega)
      have hh : p.val.2.toNat≤b := by omega
      convert HY p.val.2.toNat hh using 1
      exact Subtype.ext (Prod.ext h₁ HE.symm)
  exact {preconnected := fun x y => (H x).symm.trans (H y), nonempty := ⟨o⟩}

def ellShape {k : ℕ} (hk : 0<k) : Shape k where
  cells := ell (armA k) (armB k)
  has_origin := ell_hor _ _ 0 (by omega)
  card_le := by exact (ell_card ..).trans (arm_sum hk) |>.le
  connected := ell_connected _ _

#print axioms ell_connected
end KiwiLean.AuditA4
