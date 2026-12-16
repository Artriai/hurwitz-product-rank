/-
  Audit queries, not a formalization of the attached mathematical note.
  Target: openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
  Prepared against the source, NOT run here. See the project README.
-/
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Velocity
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Over
import OAI.NumberTheory.Transcendence.MixedTate.OverOne
import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace

open OAI.NumberTheory.Transcendence.MixedTate

-- Which indices and values does the released theorem cover?
#print DLIndex
#print DLIndex.val
#print DirichletOver
#print DirichletOverOne

-- Input V of the note and the field of constants.
#print PolylogVelocity
#print PolylogVelocityTheorem
#check PolylogVelocityTheorem.assembled
#print axioms PolylogVelocityTheorem.assembled
#check @logField_le_F1 OneKummerTheory.assembled
#print axioms OneKummerTheory.assembled

-- Alternatively use the upstream independence result directly.
#check DirichletOverOne.assembled
#print axioms DirichletOverOne.assembled
example : AlgebraicIndependent F1 DLIndex.val :=
  DirichletOver.all DirichletOverOne.assembled

-- Used ONLY in the optional section on approximation.
#check OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace
#print axioms OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace
