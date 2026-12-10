module

public import KiwiLean.Wave51_7ProofReplay
meta import Lean

/-! Decode the bundled resolution trace and give it to the kernel replayer. The
decoder produces candidate proof data. Seed validation and every inference are
checked by the kernel before the certificate theorem is accepted. -/

set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

public section
namespace KiwiLean.Wave51_7

open Lean Elab Command

run_cmd do
  let source ← IO.FS.realPath (← getFileName)
  let some repo := source.parent.bind (·.parent) |>.bind (·.parent)
    | throwError "could not locate the repository root for the Wave 51.7 certificate"
  let bundle := repo / "results/number-theory-and-additive" /
    "wave-51-7-aragao-chapman-ortega-souza-interval-schur/checks"
  let bundle := (← IO.getEnv "WAVE51_7_BUNDLE_DIR").map System.FilePath.mk |>.getD bundle
  let decoded ← IO.Process.output {
    cmd := "python3"
    args := #[(bundle / "replay-schur-resolution.py").toString,
      (bundle / "schur-quarter-resolution-v1.xz").toString, "--format", "grouped", "--seed-tags"]
  }
  if decoded.exitCode ≠ 0 then
    throwError "Wave 51.7 certificate decoding failed: {decoded.stderr}"
  logInfo m!"{decoded.stderr.trimAscii.toString}"
  IO.FS.withTempFile fun handle trace => do
    handle.putStr decoded.stdout
    handle.flush
    let path := Syntax.mkStrLit trace.toString
    let proofName := mkIdent `quarterTraceProof
    elabCommand (← `(resolution_replay $proofName:ident from $path:str))

#print axioms quarterTraceProof

end KiwiLean.Wave51_7
