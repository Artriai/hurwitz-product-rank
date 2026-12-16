import HurwitzRank.Transport
import OAI.NumberTheory.Transcendence.Fields.Core
import OAI.NumberTheory.Transcendence.MixedTate.OverOne
import OAI.NumberTheory.Transcendence.Exponential.ME.Lindemann
import OAI.NumberTheory.Transcendence.Exponential.ME.Estimates

/-! Precise input boundary. No hypothesis of transcendence of π is needed:
the small Hermite / Lindemann–Weierstrass subdevelopment compiles locally. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.Exponential.ME
open IntermediateField
namespace HurwitzRank

theorem tau_transcendental : Transcendental qbar tatePeriod := by
  have hLW : LindemannWeierstrass :=
    LindemannWeierstrass.assemblyStep
      (LWSeparation.assemblyStep HeightInput.assemblyStep LWEstimates.assemblyStep)
  apply (Algebra.IsAlgebraic.transcendental_iff ℚ qbar).mp
  intro h
  let z : qbar := ⟨tatePeriod, mem_algebraicClosure_iff.mpr h⟩
  have he : z = 0 := LinearIndependent.injective hLW (by
    change Complex.exp tatePeriod = Complex.exp 0
    rw [exp_tatePeriod,Complex.exp_zero])
  exact tatePeriod_ne_zero (congrArg Subtype.val he)

theorem independent_periods (hd : DirichletOver F1) (hτ : tatePeriod ∈ F1) :
    AlgebraicIndependent qbar periods := by
  unfold periods
  rw [ai_sum_comm,ai_sum_iff]
  refine ⟨(algebraicIndependent_singleton_iff ()).mpr tau_transcendental, hd.all.mono_base ?_⟩
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨_,rfl⟩
  exact hτ

end HurwitzRank
