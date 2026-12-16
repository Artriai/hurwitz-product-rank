import HurwitzRank.Rank
import HurwitzRank.Statements
import HurwitzRank.Counterexample

/-! Main conjectures, exposing only the requested upstream input parameters. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open HurwitzZeta Polynomial
namespace HurwitzRank

theorem strong_chowla_milnor (hd : DirichletOver F1) (hτ : tatePeriod ∈ F1)
    {p n : ℕ} (hp : 1 < p) (hn : 1 < n) :
    LinearIndependent ℚ (fun a : Option (U p) =>
      a.elim 1 (fun u => hurwitzZeta (arg u : UnitAddCircle) n)) :=
  strong_chowla_milnor_from (independent_periods hd hτ) hp hn

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] {q m : ι → ℕ}

theorem hamahata_5_2 (hd : DirichletOver F1) (hτ : tatePeriod ∈ F1)
    (hp : ∀ i, 2 < q i) (hq : Pairwise (fun i j => (q i).Coprime (q j)))
    (hK : Irreducible (cyclotomic (∏ i, q i) K)) (hm : ∀ i, 0 < m i) :
    LinearIndependent K (fun a : Grid q =>
      ∏ i, Complex.ofReal (iteratedDeriv (m i) psi (arg (a i)))) :=
  hamahata_from (independent_periods hd hτ) hp hq hK hm

theorem strong_hamahata [Nonempty ι] (hd : DirichletOver F1) (hτ : tatePeriod ∈ F1)
    (hp : ∀ i, 1 < q i) (hq : Pairwise (fun i j => (q i).Coprime (q j)))
    (hK : Irreducible (cyclotomic (∏ i, q i) K)) (hm : ∀ i, 0 < m i) :
    LinearIndependent K (fun a : Option (Grid q) => a.elim 1 (psiProduct m)) :=
  strong_hamahata_from (independent_periods hd hτ) hp hq hK hm

end HurwitzRank
