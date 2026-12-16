import HurwitzRank.Base
import OAI.NumberTheory.Transcendence.MixedTate.OneKummer

/-! Exact interface adapter. It is NOT a proof of the two assembly theorems.
In the full upstream build, the arguments would be supplied by
DirichletOverOne.assembled and OneKummerTheory.assembled. -/
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
namespace HurwitzRank

theorem from_assembly_types (hd : DirichletOverOne) (hK : OneKummerTheory) :
    DirichletOver F1 ∧ tatePeriod ∈ F1 := by
  let _ : OneKummerTheory := hK
  refine ⟨hd,logField_le_F1 (mem_logField ?_)⟩
  rw [exp_tatePeriod]
  exact qbar.one_mem

end HurwitzRank

