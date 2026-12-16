import HurwitzRank.MainProof
import HurwitzRank.Digamma

/-! Bridge the actual positive-order derivatives of log Γ to Mathlib's Hurwitz
zeta, and carry independence across the nonzero common factorial multiplier. -/
noncomputable section
open OAI.NumberTheory.Transcendence
open HurwitzZeta Polynomial Finset
namespace HurwitzRank

def arg {p : ℕ} (a : U p) : ℝ := a.val.val / p

theorem arg_range {p : ℕ} (hp : 1 < p) (a : U p) : arg a ∈ Set.Ioo 0 1 := by
  have : Fact (1 < p) := ⟨hp⟩
  have : NeZero p := ⟨by omega⟩
  have h : 0 < a.val.val := ZMod.val_pos.mpr a.isUnit.ne_zero
  have hp' : (0:ℝ) < p := by positivity
  exact ⟨by unfold arg; positivity,(div_lt_one hp').mpr (by exact_mod_cast a.val.val_lt)⟩

theorem Z_value {p n : ℕ} [NeZero p] (hp : 1 < p) (hn : 2 ≤ n) (a : U p) :
    (Z n (arg a) : ℂ) = X n a := by
  have hx : arg a ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self (arg_range hp a)
  have h := (hasSum_hurwitzZeta_of_one_lt_re hx (re_gt_one hn)).tsum_eq
  rw [Z,Complex.ofReal_tsum,X,ZMod.toAddCircle_apply]
  simpa only [arg,zterm,Complex.cpow_natCast,one_div,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_natCast] using h

theorem psi_value {p m : ℕ} [NeZero p] (hp : 1 < p) (hm : 0 < m) (a : U p) :
    Complex.ofReal (iteratedDeriv m psi (arg a)) = (gammaCoeff m:ℂ) * X (m+1) a := by
  obtain ⟨hl,hr⟩ := arg_range hp a
  rw [polygamma hm ⟨hl,by linarith⟩,Complex.ofReal_mul,Z_value hp (by omega)]

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q m : ι → ℕ} [∀ i, NeZero (q i)]

def psiProduct (m : ι → ℕ) (a : Grid q) : ℂ :=
  ∏ i, Complex.ofReal (iteratedDeriv (m i) psi (arg (a i)))

def factor (m : ι → ℕ) : ℂ := ∏ i, (gammaCoeff (m i):ℂ)

omit [DecidableEq ι] in
theorem factor_ne (m : ι → ℕ) : factor m ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => Complex.ofReal_ne_zero.mpr (gammaCoeff_ne _)

omit [DecidableEq ι] in
theorem product_value (hp : ∀ i, 1 < q i) (hm : ∀ i, 0 < m i) (a : Grid q) :
    psiProduct m a = factor m * Xprod (fun i => m i + 1) a := by
  unfold psiProduct factor Xprod
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => psi_value (hp i) (hm i) _

theorem psi_independent (ha : AlgebraicIndependent qbar periods)
    (hp : ∀ i, 1 < q i) (hq : Pairwise (fun i j => (q i).Coprime (q j)))
    (hK : Irreducible (cyclotomic (∏ i, q i) K)) (hm : ∀ i, 0 < m i) :
    LinearIndependent K (psiProduct (q := q) m) := by
  have hw : ∀ i, 2 ≤ m i + 1 := by intro i; have := hm i; omega
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine Fintype.linearIndependent_iff.mp (independent_grid ha hq hK hw) c ?_
  simp only [Algebra.smul_def,product_value hp hm,mul_left_comm _ (factor m),
    ← Finset.mul_sum] at hc
  simpa only [Algebra.smul_def] using (mul_eq_zero.mp hc).resolve_left (factor_ne m)

end HurwitzRank
