import Erdos64
import Lean.Util.CollectAxioms

/-!
Run from the Lean package with `lake env lean checks/Paper.lean`.
The first check follows dependencies from *all* imported theorem constants
in this library, including private and generated theorems. The second
reports the actual dependencies of selected results individually.
-/

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.startsWith "Erdos64." then
      modules := modules + 1
      for ci in data.constants do
        if let .thmInfo info := ci then
          roots := roots.push info.name
  unless modules == 250 do
    throwError "Expected 250 local modules, got {modules}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless allowedAxioms.contains ax do
      throwError "Unexpected axiom {ax}"
  IO.println s!"Modules {modules}, theorem constants {roots.size}, axioms {state.axioms}"

#check @Erdos64.ExpanderExactCycles.exact_even_cycle_window
#print axioms Erdos64.ExpanderExactCycles.exact_even_cycle_window
#check @Erdos64.ExpanderDegreeMoments.degree_volume_conductance_iff
#print axioms Erdos64.ExpanderDegreeMoments.degree_volume_conductance_iff
#check @Erdos64.ExpanderDegreeMoments.exact_degree_even_cycle_window
#print axioms Erdos64.ExpanderDegreeMoments.exact_degree_even_cycle_window
#check @Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_power_isoperimetry
#print axioms Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_power_isoperimetry
#check @Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_log_isoperimetry
#print axioms Erdos64.ExpanderExactCycles.exact_even_cycle_window_of_log_isoperimetry
#check @Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_power_profile
#print axioms Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_power_profile
#check @Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_log_profile
#print axioms Erdos64.ExpanderExactCycles.eventually_hasPowerCycle_of_log_profile
