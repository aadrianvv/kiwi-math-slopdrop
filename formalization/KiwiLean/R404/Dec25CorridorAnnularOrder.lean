import KiwiLean.R404.Dec25CorridorArmLastHits
import KiwiLean.R404.PivotalRimWalk

/-! Order four annular arms at their last hits of *any* enclosed square;
no concentricity or smoothness of the outer board is used.  The
clockwise order is the actual discrete rim order, not a labeling one
is free to choose.  The inputs below are ordinary finite paths and a
missing outer pairing, so this applies as the inner center is moved. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock Nolin Nolin.Gates PivotalAngle
open scoped Classical

private def crossed (a b c d:Fin 4):Prop:=
  ¬((a<b ∧ b<c ∨ c<b ∧ b<a) ↔ (a<d ∧ d<c ∨ c<d ∧ d<a))
private instance (a b c d:Fin 4):Decidable (crossed a b c d):=by unfold crossed;infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem parity_table : ∀ (a b c d:Fin 4)(w:Bool),a≠b→a≠c→a≠d→
    b≠c→b≠d→c≠d→crossed a b c d→ ∃z:Bool,
    parityColor z a=parityColor w 0 ∧ parityColor z b=parityColor w 1 ∧
    parityColor z c=parityColor w 2 ∧ parityColor z d=parityColor w 3:=by decide

private theorem phase_of_interlace {f:Fin 4→ℤ}(ord:StrictMono f)(τ:Equiv.Perm (Fin 4))
    (cross:interlace (f (τ 0)) (f (τ 1)) (f (τ 2)) (f (τ 3)))(w:Bool):
    ∃ b:Bool,∀i,parityColor b (τ i)=parityColor w i :=by
  simp only [interlace,ord.lt_iff_lt] at cross
  obtain ⟨b,b0,b1,b2,b3⟩:=parity_table (τ 0) (τ 1) (τ 2) (τ 3) w
    (τ.injective.ne (by decide)) (τ.injective.ne (by decide)) (τ.injective.ne (by decide))
    (τ.injective.ne (by decide)) (τ.injective.ne (by decide)) (τ.injective.ne (by decide)) cross
  refine ⟨b,fun i=>?_⟩
  fin_cases i <;> assumption

theorem ordered_tails {D T:Set Site}{p q e:Fin 4→Site}{P:Fin 4→Set Site}{s:ℕ}{u:Config}{w:Bool}
    (sp:1≤s)(small:boxAround 0 (s+1)⊆D)
    (start:∀i,latticeDist 0 (p i)≤s+1)(distal:∀i,s+1<latticeDist 0 (q i))
    (walk:∀i,Walk (P i) (p i) (q i))(off:Pairwise fun i j=>Disjoint (P i) (P j))
    (sub:∀i,P i⊆D)(col:∀i z,z∈P i→u z=parityColor w i)
    (edge:∀i,adjacent (q i) (e i))(ex:∀i,e i∉D)(target:∀i,e i∈T)
    (last:∀i,u (e i)=parityColor w i)(inj:Function.Injective e)
    (miss:¬connectors D (q 0) (q 2) (q 1) (q 3)):
    Nonempty (InnerOrdered s T u) :=by
  let t:=s+1
  choose x rim leg using fun i=>last_square_contact (walk i) (start i) (distal i)
  let Q i:=P i∩insert (x i) (boxAround 0 t)ᶜ
  have qoff:Pairwise fun i j=>Disjoint (Q i) (Q j):=
    fun _ _ n=>(off n).mono inter_subset_left inter_subset_left
  let f i:=rimKey t (x i)
  have fi:Function.Injective f:=by
    intro i j h
    have eq: x i=x j := (rimAt_key (rim i)).symm.trans ((congrArg (rimAt (t:ℤ)) h).trans (rimAt_key (rim j)))
    by_contra ne
    exact disjoint_left.mp (qoff ne) (leg i).1 (eq.symm ▸ (leg j).1)
  have ordering:interlace (f 0) (f 1) (f 2) (f 3):=by
    by_contra na
    have join:=split_if_not_interlace (show 2≤t by dsimp [t];omega)
      (rim 0) (rim 2) (rim 1) (rim 3) (fi.ne (by decide)) (fi.ne (by decide))
      (fi.ne (by decide)) (fi.ne (by decide)) na
    exact miss (carry_connectors (P:=Q) small (fun i _ h=>sub i h.1)
      (fun _ _ h=>h.2) qoff leg join)
  let σ:=Tuple.sort f
  have sorted:StrictMono (fun i=>f (σ i)):=(Tuple.monotone_sort f).strictMono_of_injective (fi.comp σ.injective)
  obtain ⟨v,hv⟩:=phase_of_interlace sorted σ.symm (by simpa only [Equiv.apply_symm_apply] using ordering) w
  have colors(i:Fin 4):parityColor w (σ i)=parityColor v i:=by
    simpa only [Equiv.symm_apply_apply] using (hv (σ i)).symm
  let L i:=insert (e i) (Q i)
  have dis:Pairwise fun i j=>Disjoint (L i) (L j):=by
    intro i j ne
    apply disjoint_left.mpr
    rintro a (h|r) (g|t')
    · exact ne (inj (h.symm.trans g))
    · exact ex i (h ▸ sub j t'.1)
    · exact ex j (g ▸ sub i r.1)
    · exact disjoint_left.mp (qoff ne) r t'
  have nested:boxAround 0 s⊆boxAround 0 t:=fun _ h=>(show latticeDist 0 _≤s from h).trans (Nat.le_succ s)
  refine ⟨⟨v,x ∘ σ,fun i=>rim _,sorted,fun i=>L (σ i),fun _ _ h=>dis (σ.injective.ne h),?_,?_⟩⟩
  · intro i z h
    rcases h with z0|z1
    · subst z
      exact ⟨fun hz=>ex _ (small (nested hz)),(last _).trans (colors i)⟩
    refine ⟨?_,(col _ _ z1.1).trans (colors i)⟩
    intro hz
    rcases z1.2 with z0|z0
    · rw [z0] at hz
      have hh:latticeDist 0 (x (σ i))≤s:=hz
      rw [rim] at hh
      omega
    exact z0 (nested hz)
  · intro i
    exact ⟨e (σ i),target _,((leg (σ i)).mono (subset_insert _ _)).tail (edge _) (mem_insert ..)⟩

#print axioms ordered_tails
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
