module

public import KiwiLean.Wave51_7Basis
public meta import Lean

/-! Kernel replay of a grouped resolution trace. The trace supplies seed
constructors, antecedent references, and learned masks. Seed validity and
every learned conclusion are checked by Lean's kernel. -/
public meta section
namespace KiwiLean.Wave51_7.ProofReplay

open Lean Meta Elab Command Resolution

private def clause (pos neg : Nat) : Expr :=
  mkApp2 (mkConst ``Clause.mk) (mkNatLit pos) (mkNatLit neg)

private structure Entry where
  clause : Expr
  proof : Expr

private def lookup (table : Std.HashMap Nat Entry) (id : Nat) : TermElabM Entry := do
  match table[id]? with
  | some entry => return entry
  | none => throwError "unknown antecedent {id}"

private def namedProof (name : Name) (v basis target proof : Expr) : TermElabM Expr := do
  let type ← mkForallFVars #[v,basis] (mkApp2 (mkConst ``Holds) v target)
  let value ← mkLambdaFVars #[v,basis] proof
  addDecl (.thmDecl {name, levelParams := [], type, value})
  return mkApp2 (mkConst name) v basis

private def splitFields (line : String) : List String :=
  (line.trimAscii.toString.splitOn " ").filter (!·.isEmpty)

private def naturals (lineNo : Nat) (tokens : List String) : TermElabM (List Nat) :=
  tokens.mapM fun token => match token.toNat? with
    | some n => pure n
    | none => throwError "line {lineNo}: invalid natural number"

private def trueProof : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private def seedAndMask (lineNo : Nat) (tag : String) (tokens : List String) :
    TermElabM (Expr × Expr) := do
  let values ← naturals lineNo tokens
  match tag, values with
  | "someColor", [x,p,n] => return ⟨mkApp (mkConst ``Seed.someColor) (mkNatLit x),clause p n⟩
  | "exclusive", [x,a,b,p,n] =>
    return ⟨mkApp3 (mkConst ``Seed.exclusive) (mkNatLit x) (mkNatLit a) (mkNatLit b),clause p n⟩
  | "noTriple", [x,y,c,p,n] =>
    return ⟨mkApp3 (mkConst ``Seed.noTriple) (mkNatLit x) (mkNatLit y) (mkNatLit c),clause p n⟩
  | "anchorZero", [p,n] => return ⟨mkConst ``Seed.anchorZero,clause p n⟩
  | "anchorOne", [p,n] => return ⟨mkConst ``Seed.anchorOne,clause p n⟩
  | "firstOther", [k,p,n] =>
    return ⟨mkApp (mkConst ``Seed.firstOther) (mkNatLit k),clause p n⟩
  | _, _ => throwError "line {lineNo}: invalid semantic basis record"

private def resolveNode (valuation pivot : Expr) (l r : Entry) : Entry :=
  ⟨mkApp3 (mkConst ``resolve) pivot l.clause r.clause,
    mkAppN (mkConst ``resolve_sound) #[valuation,l.clause,r.clause,pivot,l.proof,r.proof]⟩

private def resolveGroup (handle : IO.FS.Handle) (lineNo count : Nat) (valuation : Expr)
    (table : Std.HashMap Nat Entry) (start : Entry) : TermElabM Entry := do
  let mut acc := start
  for i in [:count] do
    let fields := splitFields (← handle.getLine)
    let [pivot,other,orientation] ← naturals (lineNo+i+1) fields |
      throwError "line {lineNo+i+1}: invalid binary resolution step"
    let other ← lookup table other
    match orientation with
    | 0 => acc := resolveNode valuation (mkNatLit pivot) other acc
    | 1 => acc := resolveNode valuation (mkNatLit pivot) acc other
    | _ => throwError "line {lineNo+i+1}: invalid pivot orientation"
  return acc

private def proveTrace (rootName : Name) (path : String) : TermElabM Unit := do
  let handle ← IO.FS.Handle.mk path .read
  let internal := mkPrivateName (← getEnv) rootName
  withLocalDeclD `valuation (← mkArrow (mkConst ``Nat) (mkConst ``Bool)) fun v =>
    withLocalDeclD `basis (mkApp (mkConst ``RuleBasis) v) fun basis => do
      let mut table : Std.HashMap Nat Entry := {}
      let mut lineNo := 0
      let mut last : Option Nat := none
      repeat
        let line ← handle.getLine
        if line.isEmpty then break
        lineNo := lineNo+1
        match splitFields line with
        | [] => pure ()
        | "b" :: idText :: tag :: tokens =>
          let some id := idText.toNat? | throwError "line {lineNo}: invalid basis index"
          if table.contains id then throwError "line {lineNo}: duplicate clause index {id}"
          let (seed,target) ← seedAndMask lineNo tag tokens
          let proof := mkAppN (mkConst ``Seed.sound) #[v,basis,seed,trueProof]
          let named ← namedProof (internal.appendIndexAfter id) v basis target proof
          table := table.insert id ⟨target,named⟩
        | "g" :: tokens =>
          let [id,parent,count,pos,neg] ← naturals lineNo tokens |
            throwError "line {lineNo}: invalid group header"
          if table.contains id then throwError "line {lineNo}: duplicate clause index {id}"
          let acc ← resolveGroup handle lineNo count v table (← lookup table parent)
          lineNo := lineNo+count
          let target := clause pos neg
          let named ← namedProof (internal.appendIndexAfter id) v basis target acc.proof
          table := table.insert id ⟨target,named⟩
          last := some id
          if id%10000 = 0 then
            IO.eprintln s!"Resolution replay checked clause {id}"
        | _ => throwError "line {lineNo}: unexpected trace record"
      match last with
      | none => throwError "trace has no derived clause"
      | some id =>
        let entry ← lookup table id
        discard <| namedProof rootName v basis entry.clause entry.proof

/-- Replay groups of binary resolution steps from semantically checked basis
clauses. The kernel validates each complete learned clause against its literal
mask, and the public theorem derives the last clause of the trace. -/
syntax (name := resolutionReplay) "resolution_replay " ident " from " str : command

@[command_elab resolutionReplay] def elabResolutionReplay : CommandElab := fun stx => do
  let `(resolution_replay $name:ident from $path:str) := stx | throwUnsupportedSyntax
  let rootName := (← getCurrNamespace) ++ name.getId
  liftTermElabM <| proveTrace rootName path.getString

end KiwiLean.Wave51_7.ProofReplay
