import P08
import Lean.Util.CollectAxioms

/-! Audit imported project theorems, including private lemmas and generated
equation theorems. Run from the directory containing the Lake configuration. -/

private def projectModules : Array Lean.Name :=
  (((include_str "sources.tsv").splitOn "\n").drop 1 |>.filterMap
    fun line => if line.isEmpty then none else some ((line.splitOn "\t").head!).toName).toArray

open Lean in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut theorems := 0
  let mut state : CollectAxioms.State := {}
  let chosen := (env.header.moduleNames.zip env.header.moduleData).filter fun (mod, _) => projectModules.contains mod
  for (mod, data) in chosen do
    let mut count := 0
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if ci matches .axiomInfo _ then
        throwError "Project axiom {ci.name} in {mod}"
      unless ci matches .thmInfo _ do continue
      -- Keep the visited set between theorems: shared dependencies need a single traversal.
      let (_, updated) := ((CollectAxioms.collect ci.name).run env).run state
      state := updated
      for ax in state.axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {ci.name}"
      count := count + 1
    logInfo m!"{mod}: {count} theorems"
    modules := modules + 1
    theorems := theorems + count
  unless modules == 14 do throwError "Expected 14 project modules, found {modules}"
  logInfo m!"{theorems} theorems across {modules} mathematical modules passed the axiom audit."
