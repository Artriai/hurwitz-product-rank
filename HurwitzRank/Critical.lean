import HurwitzRank.Noncritical
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp

/-! The critical summands: normalized Bernoulli expressions are rational.
The conjugation identity keeps track of the cyclotomic phase of the inverse DFT. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open ZMod DirichletCharacter HurwitzZeta Complex

namespace HurwitzRank
variable {q k : ℕ} [NeZero q]

def paired (k : ℕ) (a : ZMod q) : ℂ :=
  expZeta (toAddCircle a) k + (-1 : ℂ)^k * expZeta (-toAddCircle a) k

theorem paired_rat (hk : 2 ≤ k) (a : ZMod q) :
    ∃ r : ℚ, paired k a = tatePeriod^k * (r:ℂ) := by
  let x : ℝ := a.val / q
  let b : ℚ := a.val / q
  have hx : x ∈ Set.Icc 0 1 :=
    ⟨by unfold x; positivity, (div_le_one (by exact_mod_cast NeZero.pos _)).mpr
      (by exact_mod_cast a.val_lt.le)⟩
  have he (j : ℕ) :
      ((Polynomial.bernoulli j).map (algebraMap ℚ ℂ)).eval (x : ℂ) =
        ((Polynomial.bernoulli j).eval b : ℚ) := by
    rw [show (x : ℂ) = algebraMap ℚ ℂ b by
      simp only [x,b,ofReal_div,ofReal_natCast,map_div₀,map_natCast], Polynomial.eval_map_apply]
    rfl
  refine ⟨-((Polynomial.bernoulli k).eval b) / (k.factorial : ℚ), ?_⟩
  rw [paired,toAddCircle_apply]
  change expZeta (x : UnitAddCircle) k + (-1:ℂ)^k * expZeta (-(x : UnitAddCircle)) k = _
  rcases Nat.even_or_odd k with ⟨l,hl⟩ | ⟨l,hl⟩
  · have hl' : k = 2*l := by omega
    have hc := cosZeta_two_mul_nat (k := l) (by omega) hx
    rw [cosZeta_eq,he] at hc
    rw [hl',pow_mul,show (-1:ℂ)^2 = 1 by norm_num,one_pow,one_mul]
    push_cast
    rw [(div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mp hc]
    rw [tatePeriod,mul_pow _ I,pow_mul I,I_sq,pow_succ (-1:ℂ)]
    ring
  · have hs := sinZeta_two_mul_nat_add_one (k := l) (by omega) hx
    rw [sinZeta_eq,he] at hs
    rw [hl,pow_succ,pow_mul,show (-1:ℂ)^2 = 1 by norm_num,one_pow,one_mul,
      neg_one_mul,← sub_eq_add_neg]
    push_cast
    rw [(div_eq_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) I_ne_zero)).mp hs]
    rw [tatePeriod,mul_pow _ I,pow_succ I,pow_mul I,I_sq,pow_succ (-1:ℂ)]
    ring

def amp (χ : Chi q) (j : ZMod q) : ℂ := 𝓕⁻ χ j

theorem amp_alg (χ : Chi q) (j : ZMod q) : amp χ j ∈ qbar := by
  rw [amp,invDFT_apply,smul_eq_mul]
  refine qbar.mul_mem (qbar.inv_mem (qbar.natCast_mem _)) (sum_mem fun a _ => ?_)
  rw [smul_eq_mul]
  refine qbar.mul_mem ?_ (character_alg χ a)
  apply IsIntegral.of_pow (NeZero.pos q)
  rw [← AddChar.map_nsmul_eq_pow]
  simp [isIntegral_one]

theorem amp_parity (χ : Chi q) (j : ZMod q) : amp χ (-j) = χ (-1) * amp χ j := by
  let A := 𝓕⁻ χ
  have e : 𝓕 A = χ := dft.apply_symm_apply _
  have f : (fun j => A (-j)) = χ (-1) • A := by
    apply dft.injective
    rw [dft_comp_neg, _root_.map_smul, e]
    ext x : 1
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul, neg_one_mul]
  exact congrFun f j

theorem paired_L (hk : 2 ≤ k) (χ : Chi q) (hp : χ (-1) = (-1 : ℂ)^k) :
    2 * L k χ = ∑ j : ZMod q, amp χ j * paired k (-j) := by
  have h1 : (k:ℂ) ≠ 1 := fun e => by have h := re_gt_one hk; simp [e] at h
  have he : 𝓕 (amp χ) = χ := dft.apply_symm_apply _
  rw [L,← LFunction_eq_LSeries _ (re_gt_one hk)]
  conv_lhs => rw [← he,LFunction_dft (amp χ) (Or.inr h1),two_mul]
  nth_rw 2 [← Equiv.sum_comp (Equiv.neg _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.neg_apply,amp_parity,hp,paired,map_neg _ (-j)]
  ring

namespace Move
variable (m : Move)

theorem amp_twist (χ : Chi q) (hu : IsUnit (m.u : ZMod q))
    (hσ : ∀ a : ZMod q, m.σ (stdAddChar a) = stdAddChar ((m.u : ZMod q)*a))
    (j : ZMod q) :
    m.σ (amp χ j) = (m.σ (χ m.u))⁻¹ * amp (twist m.σ χ) j := by
  have h₀ : m.σ (χ m.u) ≠ 0 := (hu.map χ).map m.σ |>.ne_zero
  apply mul_left_cancel₀ h₀
  rw [← mul_assoc,mul_inv_cancel₀ h₀,one_mul]
  simp only [amp,invDFT_apply,smul_eq_mul,map_mul,map_inv₀,map_natCast,map_sum,hσ,
    twist_apply]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Fintype.sum_bijective _ (Units.mulLeft_bijective hu.unit) _ _ fun a => ?_
  change _ = stdAddChar ((m.u : ZMod q)*a*j) * m.σ (χ ((m.u : ZMod q)*a))
  rw [map_mul χ,map_mul m.σ,mul_assoc (m.u : ZMod q),mul_left_comm]

theorem rel_paired (hk : 2 ≤ k) (a : ZMod q) :
    m.Rel (paired k a) (m.t^k * paired k a) := by
  obtain ⟨r,hr⟩ := paired_rat hk a
  rw [hr,← mul_assoc,← mul_pow]
  exact ((Rel.tate m).pow k).mul (Rel.rat m r)

theorem rel_critical (hk : 2 ≤ k) (χ : Chi q) (hp : χ (-1) = (-1 : ℂ)^k)
    (hu : IsUnit (m.u : ZMod q))
    (hσ : ∀ a : ZMod q, m.σ (stdAddChar a) = stdAddChar ((m.u : ZMod q)*a)) :
    m.Rel (L k χ) (goalL m.σ m.u m.t k χ) := by
  have hp' : twist m.σ χ (-1) = (-1 : ℂ)^k := by
    rw [twist_apply,hp,map_pow,map_neg,map_one]
  have h : m.Rel (2 * L k χ) (2 * goalL m.σ m.u m.t k χ) := by
    rw [goalL,mul_left_comm (2:ℂ),paired_L hk _ hp,paired_L hk _ hp',Finset.mul_sum]
    refine Rel.sum _ _ _ fun j _ => ?_
    have he := (Rel.alg m (amp_alg χ j)).mul (m.rel_paired hk (-j))
    rw [m.amp_twist χ hu hσ] at he
    convert he using 1
    ring
  have hh := (Rel.rat m (1/2)).mul h
  convert hh using 1 <;> push_cast <;> ring

end Move
end HurwitzRank
