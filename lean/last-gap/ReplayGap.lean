import Lean
import Lean.Replay

/-!
Run independently of the proof modules. Inspect the complete logical
declaration set, check the exact dependencies of selected proofs, then
replay their closure from an empty kernel environment. The compiler's
unsafe auxiliary entries are excluded and forbidden as dependencies.
-/
open Lean

abbrev Batch := Std.HashMap Name ConstantInfo

def allowed : List Name := [`propext,`Quot.sound,`Classical.choice]

def collectProof (env : Environment) (seeds : List Name) : IO Batch := do
  let mut todo := seeds
  let mut checked : Batch := {}
  while !todo.isEmpty do
    let decl := todo.head!
    todo := todo.tail!
    if checked.contains decl then continue
    let some ci := env.find? decl | throw (IO.userError s!"Missing {decl}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unchecked {decl}")
    if let .axiomInfo _ := ci then
      unless allowed.contains decl do throw (IO.userError s!"Unexpected axiom {decl}")
    checked := checked.insert decl ci
    for dep in ci.getUsedConstantsAsSet do
      todo := dep :: todo
    if let .inductInfo val := ci then
      todo := val.all ++ val.ctors ++ todo
    if let .ctorInfo val := ci then
      todo := val.induct :: todo
  return checked

def boundary (env : Environment) (key : Name) (needed denied : List Name) : IO Unit := do
  let proof ← collectProof env [key]
  for n in needed do
    unless proof.contains n do throw (IO.userError s!"Missing {n} in {key}")
  for n in denied do
    if proof.contains n then throw (IO.userError s!"Unexpected {n} in {key}")
  let deps := allowed.filter (fun n => proof.contains n)
  IO.println s!"Checked {key} with {proof.size} dependencies including {deps}."
  IO.println s!"  Required {needed}"
  IO.println s!"  Excluded {denied}"

def inspectBoundaries (env : Environment) : IO Unit := do
  let records := [`GapCore.Overlap.modulo_overlap,`WordSeparation.Gap.slot_moduli,
    `GapCore.summed_multiplicity,`GapCore.Probes.section_six,`WordSeparation.Gap.Probe.distinguishes,
    `WordSeparation.Arithmetic.Moment.witness,`WordSeparation.Gap.main_clock,`WordSeparation.Gap.as_moment,
    `WordSeparation.Gap.reach_plan]
  let counter := [`WordSeparation.Gap.Scheme.at_sink,`WordSeparation.Gap.Scheme.partial_move,
    `WordSeparation.Gap.Scheme.grow,`WordSeparation.Gap.Scheme.quiet,`WordSeparation.Gap.Scheme.exact_step,
    `WordSeparation.Gap.Scheme.bit_event,`WordSeparation.Gap.Scheme.overlapping]
  let binary := [`WordSeparation.Gap.Scheme.choose_one,`WordSeparation.Gap.Scheme.detect_one,
    `WordSeparation.Gap.Match.next_key,`WordSeparation.Gap.Match.next_signal,`WordSeparation.Gap.Match.key_budget]
  let finite := [`WordSeparation.Gap.split_records,`WordSeparation.Gap.Scheme.cells_bound,
    `WordSeparation.Gap.marker,`WordSeparation.Gap.realize,`WordSeparation.Gap.quick,`WordSeparation.Gap.separate_counts]
  let complete := [`WordSeparation.Gap.finite_bound,`WordSeparation.Gap.integer,`WordSeparation.Gap.depth_log,
    `WordSeparation.Gap.quantitative,`WordSeparation.Gap.machines] ++ finite ++ binary ++ counter ++ records
  let removed := [`ReversalCore.transfer_threshold,`ReversalCore.costs,
    `ReversalCore.dfa_finite,`ReversalCore.nfa_finite,`ReversalCore.tapeCover]
  boundary env `WordSeparation.Gap.split_records records (`WordSeparation.Gap.marker :: removed)
  boundary env `WordSeparation.Gap.Scheme.overlapping counter (`WordSeparation.Gap.split_records :: removed)
  boundary env `WordSeparation.Gap.Scheme.detect_one (binary ++ counter) removed
  boundary env `WordSeparation.Gap.finite_bound (records ++ counter ++ binary ++ finite)
    (`Real.log :: removed)
  boundary env `WordSeparation.Gap.integer [`WordSeparation.Gap.close,`WordSeparation.Gap.depth_upper]
    (`Real.log :: `WordSeparation.Gap.finite_bound :: removed)
  boundary env `WordSeparation.Gap.ordered
    ([`DFA.accepts,`NFA.accepts,`WordSeparation.Models.d_equiv,`WordSeparation.Models.n_equiv] ++ complete) removed
  boundary env `WordSeparation.Gap.separator (`DFA.accepts :: `WordSeparation.Gap.ordered :: complete) removed
  boundary env `WordSeparation.Gap.nseparator (`NFA.accepts :: `WordSeparation.Gap.ordered :: complete) removed
  boundary env `WordSeparation.Gap.sep_bound (`WordSeparation.Gap.asymptotic :: `DFA.accepts :: complete) removed
  boundary env `WordSeparation.Gap.nsep_bound (`WordSeparation.Gap.asymptotic :: `NFA.accepts :: complete) removed
  boundary env `WordSeparation.Gap.maxima [`WordSeparation.Gap.attained,`WordSeparation.Gap.has_minimum,
    `WordSeparation.Gap.machines,`WordSeparation.Gap.finite_bound] removed

def localModule (m : Name) : Bool :=
  [`Gap,`Finite.Ratio,`Finite.Gap,`Arithmetic,`Models.Library].any (·.isPrefixOf m)

def replayAll (src : Environment) (roots : List Name) : IO Unit := do
  let cs ← collectProof src roots
  let init ← importModules #[{module := `Init}] {}
  for n in allowed do
    let some expected := init.find? n | throw (IO.userError s!"Missing standard axiom {n}")
    let some used := cs[n]? | throw (IO.userError s!"Standard dependency not found {n}")
    unless expected.type == used.type && expected.levelParams == used.levelParams do
      throw (IO.userError s!"Changed type for {n}")
    IO.println s!"Axiom {n} agrees with the pinned Init."
  IO.println s!"Rechecking {cs.size} declarations including transitive dependencies."
  -- The kernel generates all four quotient primitives together.
  (← IO.getStdout).flush
  let queue := cs.erase `Quot.mk |>.erase `Quot.lift |>.erase `Quot.ind
  let mut parts : Std.HashMap Nat Batch := {}
  for (n, ci) in queue do
    let some i := src.getModuleIdxFor? n | throw (IO.userError s!"No module for {n}")
    parts := parts.insert i ((parts.getD i {}).insert n ci)
  let mut kernel := (← mkEmptyEnvironment 0).toKernelEnv
  let mut total := 0
  let mut batches := 0
  for i in [:src.header.moduleNames.size] do
    let some part := parts[i]? | continue
    let next ← Environment.replay part (Environment.ofKernelEnv kernel)
    kernel := next.toKernelEnv
    batches := batches + 1
    total := total + part.size
    if batches % 250 == 0 then
      IO.println s!"Replayed {total} entries in {batches} batches."
      (← IO.getStdout).flush
  unless total == queue.size do throw (IO.userError "Incomplete replay queue")
  for (n,ci) in cs do
    let some checked := kernel.find? n | throw (IO.userError s!"Missing replay result {n}")
    unless checked.type == ci.type && checked.levelParams == ci.levelParams do
      throw (IO.userError s!"Changed type after replay {n}")
  IO.println s!"Kernel accepted {total} entries in {batches} batches. Verified {cs.size} types."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `Gap.Audit}] {}
  let mut roots := []
  let mut localCount := 0
  let mut pmods := 0
  let mut ignored := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    if [`DFA,`Ratio,`Returns].any (·.isPrefixOf m) then
      throw (IO.userError s!"Unexpected dependency {m}")
    unless localModule m do continue
    let mut count := 0
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw (IO.userError s!"Unsafe theorem {ci.name}")
        ignored := ignored + 1
        continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
      if let .thmInfo _ := ci then count := count + 1
      roots := ci.name :: roots
    pmods := pmods + 1
    localCount := localCount + count
  if localCount == 0 then throw (IO.userError "No project theorems")
  IO.println s!"Local proof includes {localCount} theorem declarations in {pmods} modules."
  IO.println s!"Ignored {ignored} nonlogical compiler entries. All logical roots {roots.length}."
  inspectBoundaries src
  replayAll src roots
