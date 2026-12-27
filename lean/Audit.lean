import FirstTriplet

/-!
# Audit

1. The statements of the main theorems, and the axioms they use.
2. A check of *every* declaration of the project: each may use only the three standard axioms of
   Lean (`propext`, `Classical.choice`, `Quot.sound`).  In particular there is no `sorry`, no
   `native_decide` and no axiom of our own.
-/

open FirstTriplet

#print axioms first_excited_state_is_triplet
#print axioms magnet_lowest_levels
#print axioms first_excited_state_any_spin
#print axioms singlets_separated
#print axioms singlets_separated_any_spin
#print axioms hubbard_lowest_levels
#print axioms hubbard_first_excited_triplet
#print axioms hubbardU_first_excited_triplet

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut definitions : Nat := 0
  let mut bad : Array Name := #[]
  for (n, c) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless (`FirstTriplet).isPrefixOf m do continue
    let ax ← liftCoreM (collectAxioms n)
    unless ax.all (allowed.contains ·) do bad := bad.push n
    if n.isInternalDetail then continue
    match c with
    | .thmInfo _ => theorems := theorems + 1
    | .defnInfo _ => definitions := definitions + 1
    | _ => pure ()
  unless bad.isEmpty do throwError "nonstandard axioms in {bad}"
  logInfo m!"checked: {theorems} theorems, {definitions} definitions, standard axioms only"
