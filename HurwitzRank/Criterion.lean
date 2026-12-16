import HurwitzRank.EvenNec
import HurwitzRank.SignNec
import HurwitzRank.Sufficiency

/-! Theorem 5. Necessity is a separate unconditional theorem. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
namespace HurwitzRank
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

theorem theorem5_necessary (hp : ∀ i, 2 < q i) (hk : ∀ i, 2 ≤ k i)
    (hi : LinearIndependent K (blockValue (q := q) k)) :
    evenSeparated q k ∧ signGroup K q k = ⊤ := by
  have hin := sig_necessary hk hi
  exact ⟨even_necessary hk hin, sign_necessary hp hk hin⟩

theorem theorem5 (hd : DirichletOver F1) (hτ : tatePeriod ∈ F1)
    (hp : ∀ i, 2 < q i) (hk : ∀ i, 2 ≤ k i) :
    LinearIndependent K (blockValue (q := q) k) ↔
      evenSeparated q k ∧ signGroup K q k = ⊤ :=
  ⟨theorem5_necessary hp hk,fun ⟨hg,hS⟩ =>
    sig_sufficient (independent_periods hd hτ) hk (degree_forces_injective hk hg hS)⟩

end HurwitzRank
