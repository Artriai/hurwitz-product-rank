import HurwitzRank.Products
import HurwitzRank.Base

/-! Transfer statements with only the algebraic independence premise left.
Results.lean obtains it from two explicit upstream input parameters. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open HurwitzZeta Polynomial
namespace HurwitzRank

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] {q m : ι → ℕ}

theorem strong_chowla_milnor_from (ha : AlgebraicIndependent qbar periods)
    {p n : ℕ} (hp : 1 < p) (hn : 1 < n) :
    LinearIndependent ℚ (fun a : Option (U p) =>
      a.elim 1 (fun u => hurwitzZeta (arg u : UnitAddCircle) n)) := by
  have : NeZero p := ⟨by omega⟩
  have e : (X n : U p → ℂ) = fun u => hurwitzZeta (arg u : UnitAddCircle) n := by
    funext u
    rw [X,ZMod.toAddCircle_apply,arg]
  rw [←e]
  exact strong_single ha hn

theorem hamahata_from (ha : AlgebraicIndependent qbar periods)
    (hp : ∀ i, 2 < q i) (hq : Pairwise (fun i j => (q i).Coprime (q j)))
    (hK : Irreducible (cyclotomic (∏ i, q i) K)) (hm : ∀ i, 0 < m i) :
    LinearIndependent K (fun a : Grid q =>
      ∏ i, Complex.ofReal (iteratedDeriv (m i) psi (arg (a i)))) := by
  classical
  have : ∀ i, NeZero (q i) := fun i => ⟨by have := hp i; omega⟩
  exact psi_independent ha (fun i => lt_trans (by decide) (hp i)) hq hK hm

theorem strong_hamahata_from [Nonempty ι] (ha : AlgebraicIndependent qbar periods)
    (hp : ∀ i, 1 < q i) (hq : Pairwise (fun i j => (q i).Coprime (q j)))
    (hK : Irreducible (cyclotomic (∏ i, q i) K)) (hm : ∀ i, 0 < m i) :
    LinearIndependent K (fun a : Option (Grid q) => a.elim 1 (psiProduct m)) := by
  classical
  have : ∀ i, NeZero (q i) := fun i => ⟨by have := hp i; omega⟩
  let r : K := ∏ i, (-1:K)^(m i + 1) * (m i).factorial
  have hr : algebraMap K ℂ r = factor m := by
    simp only [r,factor,gammaCoeff,map_prod,map_mul,map_pow,map_neg,map_one,map_natCast,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,
      Complex.ofReal_natCast]
  have hr0 : r ≠ 0 := by
    intro he
    rw [he,map_zero] at hr
    exact factor_ne m hr.symm
  have hw : ∀ i, 2 ≤ m i + 1 := by intro i; have := hm i; omega
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let d : Option (Grid q) → K := fun a => a.elim (c none) (fun b => c (some b)*r)
  have hd : ∀ a, d a = 0 := by
    refine Fintype.linearIndependent_iff.mp (strong_grid ha hq hK hw) d ?_
    rw [Fintype.sum_option] at hc ⊢
    simp only [d,Option.elim_none,Option.elim_some,Algebra.smul_def,mul_one,
      map_mul,hr,mul_assoc,product_value hp hm] at hc ⊢
    exact hc
  rintro (_ | a)
  · exact hd none
  · exact (mul_eq_zero.mp (show c (some a)*r = 0 from hd (some a))).resolve_right hr0

end HurwitzRank
