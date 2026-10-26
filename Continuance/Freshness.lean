import Continuance.CPSCompilerPreservation

namespace Continuance

theorem cpsLookup_fresh (names : CPSNamesBelow env supply) (fresh : supply ≤ name) :
    cpsLookup env name = none := by
  cases found : cpsLookup env name with
  | none => rfl
  | some value =>
      have := cpsLookup_nameBelow names found
      omega

theorem cpsAllocatedNames_injective (supply left right : Nat) :
    supply + left = supply + right ↔ left = right := by omega

def cpsAllocate (env : CPSEnv) (supply : Nat) : List CPSValue → CPSEnv
  | [] => env
  | value :: rest => cpsAllocate (.bind supply value env) (supply + 1) rest

theorem cpsAllocate_names (values : List CPSValue) (names : CPSNamesBelow env supply) :
    CPSNamesBelow (cpsAllocate env supply values) (supply + values.length) := by
  induction values generalizing env supply with
  | nil => simpa [cpsAllocate] using names
  | cons value rest ih =>
      have allocated := ih (cpsNamesBelow_bind names (show supply < supply + 1 by omega) value)
      simpa [cpsAllocate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using allocated

theorem cpsAllocate_lookup_old (values : List CPSValue) (old : name < supply) :
    cpsLookup (cpsAllocate env supply values) name = cpsLookup env name := by
  induction values generalizing env supply with
  | nil => rfl
  | cons value rest ih =>
      rw [cpsAllocate, ih (show name < supply + 1 by omega)]
      simp [cpsLookup, show supply ≠ name by omega]

theorem cpsAllocate_context (values : List CPSValue)
    (names : CPSNamesBelow env supply) (holds : CPSAtomContextHolds env context) :
    CPSAtomContextHolds (cpsAllocate env supply values) context := by
  induction values generalizing env supply with
  | nil => exact holds
  | cons value rest ih =>
      exact ih (cpsNamesBelow_bind names (show supply < supply + 1 by omega) value)
        (cpsAtomContextHolds_bind env context supply value names holds)

end Continuance
