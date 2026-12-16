import HurwitzRank.Fourier
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! An unconditional counterexample to the printed non-coprime lower bound.
This file imports neither the period independence results nor their interfaces. -/
noncomputable section
open Polynomial Module Submodule
namespace HurwitzRank

theorem square_bound {I : Type} [Fintype I] (x : I → ℂ) :
    finrank ℚ (span ℚ (Set.range (fun p : I × I => x p.1 * x p.2))) ≤
      Nat.choose (Fintype.card I + 1) 2 := by
  let f : Sym2 I → ℂ := Sym2.lift ⟨fun a b => x a * x b, fun _ _ => mul_comm ..⟩
  have he : Set.range (fun p : I × I => x p.1 * x p.2) = Set.range f := by
    change Set.range (f ∘ Sym2.mk.uncurry) = Set.range f
    rw [Set.range_comp,Sym2.mk_surjective.range_eq,Set.image_univ]
  rw [he,← Sym2.card]
  exact finrank_range_le_card f

theorem hamahata_2_3_counterexample :
    2 < (12:ℕ) ∧ 1 < (2:ℕ) ∧ Irreducible (cyclotomic (12*12) ℚ) ∧
    finrank ℚ (span ℚ (Set.range
      (fun p : U 12 × U 12 => X 2 p.1 * X 2 p.2))) ≤ 10 ∧
    10 * 2^2 < Nat.totient (12*12) := by
  refine ⟨by decide,by decide,cyclotomic.irreducible_rat (by decide),?_,by decide⟩
  have h := square_bound (X 2 (q := 12))
  rw [ZMod.card_units_eq_totient] at h
  exact h.trans (by decide)

end HurwitzRank
