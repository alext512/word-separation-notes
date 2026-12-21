/- Adapted from the CC0 Word Separation replay. See INPUTS.md. -/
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
  let files := args.map String.toName
  let project (n : Name) := (`WSA).isPrefixOf n || (`Reference).isPrefixOf n ||
    (`DFA).isPrefixOf n
  unless !files.isEmpty && files.all project do
    throw (IO.userError "Expected the project module list")
  let src ← importModules (files.toArray.map fun n => {module := n}) {}
  let mut roots := []
  let mut localCount := 0
  let mut pmods := 0
  let mut ignored := 0
  for m in src.header.moduleNames, data in src.header.moduleData do
    unless project m do continue
    unless files.contains m do throw (IO.userError s!"Undeclared project module {m}")
    pmods := pmods + 1
    let mut count := 0
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw (IO.userError s!"Unsafe theorem {ci.name}")
        ignored := ignored + 1
        continue
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {ci.name}")
      if let .thmInfo _ := ci then count := count + 1
      roots := ci.name :: roots
    IO.println s!"Module {m} has {count} theorem entries."
    localCount := localCount + count
  unless pmods == files.length && localCount > 0 do throw (IO.userError "Module count mismatch")
  IO.println s!"Audited sources include {localCount} theorem declarations in {pmods} modules."
  IO.println s!"Ignored {ignored} nonlogical compiler entries. All logical roots {roots.length}."
  IO.println s!"Imported {src.header.moduleNames.size} modules in total."
  let denied := [`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat]
  let legacy := [`DFA.Cubic.Inputs,`DFA.Linear.TwoClasses,`DFA.Linear.universal_gate,
    `DFA.Descent.PrimitiveLength]
  let classification := [`DFA.Verification.Tables,`DFA.Verification.OrderCoverage,
    `DFA.Verification.Coverage,`DFA.Reference.Kohl,`DFA.Descent.CoarseLength,
    `DFA.Revision.Paper.permutation_bound]
  if files.contains `Reference.Comparison then
    let need := [`WSA.References.hS_eq,`WSA.References.hT_eq,`WSA.References.run_eq,
      `DFA.pair_shortest_transfer,`DFA.regularizer_explicit]
    boundary src `WSA.References.comparison need (denied ++ legacy ++ classification)
    boundary src `WSA.References.comparison_v1 (`DFA.shortest_transfer :: need)
      (denied ++ legacy ++ classification)
  if files.contains `Reference.Natural.Diameter then
    boundary src `WSA.Natural.natural_diameter
      [`WSA.Diameter.sparse_power,`WSA.Diameter.order_bound,`DFA.DiameterProof.small_support,
       `DFA.DiameterProof.Rich.represent,`DFA.Sampling.lift_one]
      (denied ++ legacy ++ classification)
  if files.contains `Reference.Natural.Seed then
    boundary src `WSA.Natural.seed
      [`WSA.Natural.natural_diameter,`WSA.Laws.loop_generates,`WSA.Laws.square_loop,
       `WSA.Laws.inverse_law,`DFA.Bounds.natural_universal,`DFA.Bounds.copy_inverse]
      (denied ++ legacy ++ classification)
  if files.contains `Reference.Natural.Square then
    let independent := denied ++ legacy ++ classification ++ [`WSA.XuReganUpper,
      `WSA.square_lower_of_xu_regan,`WSA.References.square_lower_of_tables,
      `DFA.Cited.finiteSimpleGroups,`DFA.Revision.Paper.identity_lengths]
    boundary src `WSA.Natural.permutation
      [`WSA.Natural.log_global,`WSA.Laws.half_scale,`WSA.Laws.make_budget,
       `WSA.Laws.recurrence,`WSA.Jordan.Primitive.unique_large,`WSA.Natural.seed,
       `DFA.Bounds.natural_universal,`DFA.DiameterProof.small_support] independent
    boundary src `WSA.square_lower
      [`WSA.Natural.permutation,`WSA.Natural.deterministic,`WSA.permutation_transfer,
       `WSA.square_lower_of_estimate,`WSA.identity_bound,`WSA.simultaneous_restriction,
       `WSA.PolyEq.lt_min,`WSA.lowerIndex_length,`WSA.card_runs] independent
    if files.contains `Reference.Natural.Paper then
      boundary src `WSA.Paper.costs
        [`WSA.unrestricted_minimum,`WSA.polynomial_minimum,`WSA.polynomial_ambiguity,
         `WSA.ambiguity,`WSA.Accepting,`WSA.card_runs] independent
      boundary src `WSA.Paper.one
        [`WSA.Paper.endpoints,`WSA.Natural.via_comparison,`WSA.References.comparison_v1,
         `WSA.Mean.floor_bound,
         `WSA.Mean.simultaneous,`WSA.Factors.variation,`WSA.Factors.integer_prime,
         `WSA.PrimePower.higher_count,`WSA.Length.floor_limit,`WSA.PolyEq.lt_min]
        (independent ++ [`WSA.square_lower,`WSA.simultaneous_restriction,`WSA.PrimeCycles.toll_le])
      boundary src `WSA.paper
        [`WSA.Paper.one,`WSA.Paper.two,`WSA.Journey.exact_threshold,
         `WSA.Mean.both_encodings,`WSA.Natural.permutation] independent
      if files.contains `Reference.Natural.Claims then
        let some (.thmInfo th) := src.find? `WSA.frozen
          | throw (IO.userError "Expected the closed frozen theorem")
        unless th.levelParams.isEmpty && th.type == mkConst `WSA.Frozen do
          throw (IO.userError "The frozen theorem should have no parameters")
        let some (.inductInfo ty) := src.find? `WSA.Frozen
          | throw (IO.userError "Expected the assertion structure")
        unless ty.levelParams.isEmpty && ty.type == mkSort .zero && ty.numParams == 0 do
          throw (IO.userError "The frozen statement should be a closed proposition")
        let some (.ctorInfo ctor) := src.find? `WSA.Frozen.mk
          | throw (IO.userError "Missing assertion constructor")
        unless ctor.numFields == 7 do throw (IO.userError "Expected costs and six assertions")
        IO.println "WSA.frozen proves a closed proposition with seven fields."
        boundary src `WSA.frozen
          [`WSA.Frozen.mk,`WSA.Paper.costs,`WSA.Paper.one,`WSA.Paper.two,`WSA.Boundary.lemma_three,
           `WSA.Paper.four,`WSA.Partition.lemma_five,`WSA.Partition.lemma_six,
           `WSA.Natural.permutation,`WSA.Paper.OnRows,`WSA.PolynomialAmbiguity,
           `WSA.Journey.exact_threshold,`WSA.Mean.floor_bound] independent
  if files.contains `WSA.Published then
    let gapOnly := denied ++ legacy ++ classification ++ [`WSA.hT,`WSA.hS,
      `WSA.DeterministicEstimate,`WSA.XuReganUpper,`WSA.Natural.permutation,
      `WSA.gap_explicit,`WSA.simultaneous_return,`WSA.simultaneous_restriction]
    boundary src `WSA.Paper.two
      [`WSA.Paper.error_tends,`WSA.lower_density,`WSA.Journey.exact_threshold,
       `WSA.Partition.lemma_six,`WSA.directed_conversion,`WSA.reverse_conversion] gapOnly
    boundary src `WSA.Paper.witnesses
      [`WSA.Paper.direction,`WSA.Paper.directions,`WSA.below_cost,`WSA.Shared.witness,
       `WSA.growth_dichotomy,`WSA.Journey.exact_threshold] gapOnly
  if files.contains `Reference.Tables then
    boundary src `WSA.References.square_lower_of_tables
      [`DFA.Verification.Tables,`DFA.Revision.Composition.primitive_series,`DFA.Averaging.gate_charge,
       `DFA.Revision.ClassicalData.registry,`DFA.Revision.Paper.permutation_bound,
       `DFA.Revision.Paper.identity_lengths,`WSA.References.hS_eq,`WSA.References.hT_eq,
       `WSA.References.v1_from_tables,`WSA.square_lower_of_xu_regan,`WSA.identity_bound]
      (denied ++ legacy)
  let checks ← IO.FS.lines "tools/roots.txt"
  for line in checks do
    let fields := (line.splitOn " ").filter (· != "")
    if let key :: needed := fields then
      boundary src key.toName (needed.map String.toName) (denied ++ legacy ++ classification)
  replayAll src roots
