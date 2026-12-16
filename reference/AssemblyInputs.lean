/- Optional check ONLY in an already compiled, full upstream installation.
   Not a dependency of the lightweight project. Not executed for this release.
   Place this file next to the full upstream Lean project and run
   lake env lean /path/to/AssemblyInputs.lean -/
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
import OAI.NumberTheory.Transcendence.MixedTate.OverOne
import OAI.NumberTheory.Transcendence.Shared.TatePeriod
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate

example : DirichletOver F1 := DirichletOverOne.assembled

example : tatePeriod ∈ F1 := by
  let _ : OneKummerTheory := OneKummerTheory.assembled
  apply logField_le_F1
  apply mem_logField
  rw [exp_tatePeriod]
  exact qbar.one_mem

#print axioms DirichletOverOne.assembled
#print axioms OneKummerTheory.assembled

