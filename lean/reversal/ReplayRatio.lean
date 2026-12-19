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

def inspectBoundaries (env : Environment) (full basic : Bool) : IO Unit := do
  let legacy := [`DFA.Cubic.Inputs,`DFA.Linear.TwoClasses,`DFA.Linear.universal_gate,
    `DFA.Descent.PrimitiveLength]
  let external := [`DFA.Verification.Tables,`DFA.Verification.OrderCoverage,`DFA.Verification.Coverage,
    `DFA.Reference.Kohl,`DFA.Descent.CoarseLength,`DFA.Revision.Paper.permutation_bound]
  let elementary := [`WordSeparation.Returns.protected_return,`WordSeparation.Returns.via_code,
    `WordSeparation.Returns.short_returns,`ReversalCore.common_replacement,`WordSeparation.Returns.finite_transfer]
  let transfer := [`ReversalCore.Witness.costs,`WordSeparation.Ratio.states_fine,
    `WordSeparation.Ratio.real_overhead] ++ elementary
  let strip := [`DFA.Revision.Short,`WordSeparation.Ratio.IdentityEstimate] ++ legacy ++ external
  let noGroup := legacy ++ external
  let rate := [`WordSeparation.Ratio.inverse,`WordSeparation.Ratio.dyadic_cost,`DFA.Revision.Inverted.real_bound]
  if full then
    for n in legacy ++ external do
      unless env.contains n do throw (IO.userError s!"Audit name not found {n}")
  boundary env `WordSeparation.Ratio.transfer transfer strip
  boundary env `WordSeparation.Models.transfer ([`WordSeparation.Models.n_equiv,`WordSeparation.Models.d_equiv,
    `NFA.accepts,`DFA.accepts] ++ transfer) strip
  boundary env `WordSeparation.Ratio.elementary_asymptotic
    ([`WordSeparation.Arithmetic.doubling,`WordSeparation.Ratio.lcm_identity] ++ elementary) strip
  boundary env `WordSeparation.Ratio.comparison ([`WordSeparation.Ratio.S_spec] ++ elementary) strip
  boundary env `WordSeparation.Returns.general_returns
    [`WordSeparation.Returns.numbered_general,`WordSeparation.Returns.transport,`WordSeparation.Returns.protected_return,
     `WordSeparation.Returns.via_code,`WordSeparation.Returns.budget_general] strip
  boundary env `WordSeparation.Ratio.transfer_with_rounds
    [`WordSeparation.Ratio.exact_schedule,`WordSeparation.Ratio.rounds_enough,`WordSeparation.Ratio.rounds_le,
     `ReversalCore.schedule,`ReversalCore.transfer_threshold,`WordSeparation.Returns.full_returns] strip
  let direct := [`WordSeparation.Ratio.Floor.direct,`WordSeparation.Ratio.Floor.selected,
    `WordSeparation.Ratio.Floor.large_degree,`WordSeparation.Ratio.Floor.cost,
    `WordSeparation.Ratio.transfer_with_rounds,`WordSeparation.Ratio.H_spec]
  boundary env `WordSeparation.Ratio.Floor.direct direct (rate ++ strip)
  boundary env `WordSeparation.Models.greatest_either [`WordSeparation.Models.greatest,`WordSeparation.Models.either_d,
    `WordSeparation.Models.either_n,`WordSeparation.Models.included,`WordSeparation.Models.n_equiv,`WordSeparation.Models.d_equiv] strip
  if basic then return
  boundary env `WordSeparation.Ratio.strong_of_estimate
    ([`WordSeparation.Ratio.short_of_real] ++ rate ++ elementary) noGroup
  boundary env `WordSeparation.Ratio.balanced_of_short
    ([`WordSeparation.Ratio.height_witness] ++ rate ++ elementary) noGroup
  if full then
    let main := [`DFA.Verification.Tables,`DFA.Revision.Composition.primitive_series,
      `DFA.Averaging.gate_charge,`DFA.Revision.ClassicalData.registry,
      `DFA.Revision.Paper.permutation_bound,`WordSeparation.Ratio.same_minimum]
    boundary env `WordSeparation.Ratio.strong (main ++ rate ++ elementary) legacy
    boundary env `WordSeparation.Ratio.strong_library
      ([`WordSeparation.Models.greatest,`WordSeparation.Models.d_equiv,`WordSeparation.Models.n_equiv] ++ main ++ rate) legacy
    boundary env `WordSeparation.Ratio.strong_via_estimate
      ([`WordSeparation.Ratio.strong_of_estimate,`DFA.Revision.Paper.identity_lengths] ++ main) legacy
    boundary env `WordSeparation.Ratio.strong_floor
      ([`DFA.Revision.Paper.identity_lengths] ++ direct ++ main)
      ([`WordSeparation.Ratio.inverse,`WordSeparation.Ratio.strong_of_estimate] ++ legacy)
    boundary env `WordSeparation.Ratio.strong_either
      ([`WordSeparation.Models.greatest_either,`WordSeparation.Ratio.strong_floor] ++ direct ++ main) legacy
    boundary env `WordSeparation.Ratio.balanced ([`WordSeparation.Ratio.balanced_of_short] ++ main) legacy
    boundary env `WordSeparation.Ratio.synchronized
      ([`DFA.Revision.Paper.identity_lengths,`WordSeparation.Ratio.Floor.selected,
        `WordSeparation.Ratio.transfer_with_rounds,`WordSeparation.Models.greatest,
        `WordSeparation.Models.greatest_either,`ReversalCore.DAtMost.backward,
        `WordSeparation.Models.dmin_iff,`WordSeparation.Models.nmin_iff,`NFA.accepts,`DFA.accepts] ++ main)
      ([`WordSeparation.Ratio.inverse,`WordSeparation.Ratio.strong_of_estimate] ++ legacy)

def localModule (m : Name) : Bool :=
  [`Returns,`Finite.Ratio,`Ratio,`Arithmetic,`Models].any (·.isPrefixOf m)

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

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let full := args == ["full"]
  let basic := args == ["elementary"]
  unless full || basic || args == ["estimate"] do
    throw (IO.userError "Expected full, estimate or elementary.")
  let files := if full then #[`Ratio.Audit] else if basic then
    #[`Ratio.ConstructionCheck,`Ratio.DirectCheck,`Ratio.Check,`Returns.Check] else
    #[`Ratio.EstimateCheck,`Ratio.ConstructionCheck,`Ratio.DirectCheck,`Ratio.Check,`Returns.Check]
  let src ← importModules (files.map fun n => {module := n}) {}
  let mut roots := []
  let mut localCount := 0
  let mut publicCount := 0
  let mut pmods := 0
  let mut dmods := 0
  let mut ignored := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    let own := localModule m
    unless own || (`DFA).isPrefixOf m do continue
    let mut count := 0
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw (IO.userError s!"Unsafe theorem {ci.name}")
        ignored := ignored + 1
        continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
      if let .thmInfo _ := ci then count := count + 1
      roots := ci.name :: roots
    if own then
      pmods := pmods + 1
      localCount := localCount + count
    else
      dmods := dmods + 1
      publicCount := publicCount + count
  if localCount == 0 || publicCount == 0 then throw (IO.userError "No project theorems")
  IO.println s!"Local proof includes {localCount} theorem declarations in {pmods} modules."
  IO.println s!"Public proof includes {publicCount} theorem declarations in {dmods} modules."
  IO.println s!"Ignored {ignored} nonlogical compiler entries. All logical roots {roots.length}."
  inspectBoundaries src full basic
  replayAll src roots
