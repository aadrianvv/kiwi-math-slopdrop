import KiwiLean.P6a.GraphRates
import KiwiLean.P6a.Rates
import Mathlib

/-! P6b §4: saturating the moving graph-density constraint by deleting
edges, then transferring a finite volume bound to poset extrema. -/
namespace KiwiLean.P6b.Extremes
open KiwiLean.P6a Finset Filter Topology
open scoped Classical
noncomputable section

def cap (p : ℝ) (n : ℕ) := p + (1-p)/(n : ℝ)

section Saturation
variable {V : Type} [Fintype V]

/-- Instance-independent notation for the ordered nonedge set. -/
def absent (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter (fun ij ↦ ¬G.Adj ij.1 ij.2)

def prob (G : SimpleGraph V) : ℝ :=
  ((absent G).card : ℝ) / (Fintype.card V : ℝ)^2

theorem prob_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    prob G = density G := by
  have he : absent G = univ.filter (fun ij : V × V ↦ ¬G.Adj ij.1 ij.2) := by
    ext z
    simp [absent]
  rw [prob,density,he]

private def cut (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬((a=x ∧ b=y) ∨ (a=y ∧ b=x))
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm,fun H ↦ h.2 (H.elim (fun h ↦ .inr ⟨h.2,h.1⟩) (fun h ↦ .inl ⟨h.2,h.1⟩))⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

omit [Fintype V] in
private theorem cut_le (G : SimpleGraph V) (x y : V) : cut G x y ≤ G :=
  fun _ _ h ↦ h.1

variable [DecidableEq V]

private theorem cut_prob {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    prob (cut G x y) = prob G + 2/(Fintype.card V : ℝ)^2 := by
  have h₁ : (x,y) ∉ absent G := by simp [absent,h]
  have h₂ : (y,x) ∉ insert (x,y) (absent G) := by simp [absent,h.symm,h.ne.symm]
  have he : absent (cut G x y) = insert (y,x) (insert (x,y) (absent G)) := by
    apply Finset.ext
    rintro ⟨a,b⟩
    have mem (A : SimpleGraph V) : (a,b) ∈ absent A ↔ ¬A.Adj a b := by simp [absent]
    rw [mem,Finset.mem_insert,Finset.mem_insert,mem,Prod.mk.injEq,Prod.mk.injEq]
    change (¬(G.Adj a b ∧ ¬((a=x ∧ b=y) ∨ (a=y ∧ b=x)))) ↔
      (a=y ∧ b=x) ∨ (a=x ∧ b=y) ∨ ¬G.Adj a b
    tauto
  rw [prob,prob,he,card_insert_of_notMem h₂,card_insert_of_notMem h₁]
  push_cast
  ring

theorem volume_anti {G H : SimpleGraph V} (hle : H ≤ G) :
    gridVolume G ≤ gridVolume H := by
  apply le_of_tendsto_of_tendsto (gridVolume_limit G) (gridVolume_limit H)
  refine Eventually.of_forall (fun n ↦ div_le_div_of_nonneg_right ?_ (by positivity))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact mem_grid.mpr (fun S hS ↦ mem_grid.mp hx S (hS.mono hle))

/-- The subgraph with largest allowable nonedge density is at most one
unordered edge away from saturation. No transitivity is required of it. -/
theorem saturate [Nonempty V] (G : SimpleGraph V) {q : ℝ}
    (hg : prob G ≤ q) (hq : q ≤ 1) :
    ∃ K : SimpleGraph V, K ≤ G ∧ prob K ≤ q ∧
      q - 2/(Fintype.card V : ℝ)^2 ≤ prob K := by
  let S := univ.filter (fun K : SimpleGraph V ↦ K ≤ G ∧ prob K ≤ q)
  have hs : S.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,le_rfl,hg⟩⟩
  obtain ⟨K,hK,hmax⟩ := Finset.exists_max_image S prob hs
  obtain ⟨hle,hu⟩ := (mem_filter.mp hK).2
  refine ⟨K,hle,hu,?_⟩
  by_contra! hsmall
  have hd : 0 < (2:ℝ)/(Fintype.card V : ℝ)^2 := by positivity
  have hedge : ∃ x y, K.Adj x y := by
    by_contra! hn
    have him : absent K = univ := by ext z; simp [absent,hn]
    have hp : prob K = 1 := by
      rw [prob,him,card_univ,Fintype.card_prod,Nat.cast_mul,← sq,div_self (by positivity)]
    linarith
  obtain ⟨x,y,hxy⟩ := hedge
  have hk : cut K x y ∈ S := mem_filter.mpr
    ⟨mem_univ _,(cut_le K x y).trans hle,by rw [cut_prob hxy]; linarith⟩
  have h := hmax _ hk
  rw [cut_prob hxy] at h
  linarith

end Saturation

/-- Uniform finite graph bound at a nonedge-density cap. -/
def Envelope (n : ℕ) (q b : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
    Fintype.card V = n → prob G ≤ q → gridVolume G ≤ b

variable {p b : ℝ} {n : ℕ}

/-- The diagonal term is exact on both sides. The minimum uses only
the product inequality, never a false equality with an antiblocker. -/
theorem realized_bounds (hn : 0 < n) (hb : Envelope n (cap p n) b)
    {c e : ℕ} (h : Realizes n c e) :
    ((1-p) * (n.choose 2 : ℝ) ≤ c → (e : ℝ)/n.factorial ≤ b) ∧
    ((c : ℝ) ≤ p * (n.choose 2 : ℝ) → 1 ≤ (e : ℝ) * b) := by
  obtain ⟨V,_,_,_,rfl,rfl,rfl⟩ := h
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  have hn' : 0 < (Fintype.card V : ℝ) := by positivity
  constructor
  · intro hc
    rw [← volume_extensions V]
    apply hb V (compGraph V) rfl
    rw [prob_eq,comp_density,cap]
    rw [Nat.cast_choose_two] at hc
    field_simp
    linarith only [hc]
  · intro hc
    have hu : gridVolume (compGraph V)ᶜ ≤ b := by
      apply hb V (compGraph V)ᶜ rfl
      rw [prob_eq,compl_density,cap]
      rw [Nat.cast_choose_two] at hc
      field_simp
      linarith only [hc]
    have hh := volume_product (compGraph V)
    have he : ((Fintype.card V).factorial : ℝ) *
        ((extensions V : ℝ)/(Fintype.card V).factorial) = (extensions V : ℝ) := by
      have hf : 0 < ((Fintype.card V).factorial : ℝ) := by positivity
      field_simp
    rw [volume_extensions,he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hu (by positivity))

theorem envelope_extrema (hn : 0 < n) (hb : Envelope n (cap p n) b)
    (hu : ∃ c e, Realizes n c e ∧ (1-p)*(n.choose 2 : ℝ) ≤ c)
    (hl : ∃ c e, Realizes n c e ∧ (c : ℝ) ≤ p*(n.choose 2 : ℝ)) :
    (fPlus n (1-p) : ℝ)/n.factorial ≤ b ∧ 1 ≤ (fMinus n p : ℝ) * b := by
  obtain ⟨c,e,h,hc⟩ := hu
  have hmax : ∃ c, Realizes n c (fPlus n (1-p)) ∧ (1-p)*(n.choose 2 : ℝ) ≤ c :=
    Nat.sSup_mem (s := {e | ∃ c, Realizes n c e ∧ (1-p)*(n.choose 2 : ℝ) ≤ c})
      ⟨e,c,h,hc⟩ (bounded_extensions n (1-p))
  obtain ⟨c',h',hc'⟩ := hmax
  obtain ⟨d,f,hf,hd⟩ := hl
  have hmin : ∃ c, Realizes n c (fMinus n p) ∧ (c : ℝ) ≤ p*(n.choose 2 : ℝ) :=
    Nat.sInf_mem (s := {e | ∃ c, Realizes n c e ∧ (c : ℝ) ≤ p*(n.choose 2 : ℝ)})
      ⟨f,d,hf,hd⟩
  obtain ⟨d',hf',hd'⟩ := hmin
  exact ⟨(realized_bounds hn hb h').1 hc',(realized_bounds hn hb hf').2 hd'⟩

#print axioms saturate
#print axioms volume_anti
#print axioms realized_bounds
#print axioms envelope_extrema
end
end KiwiLean.P6b.Extremes
