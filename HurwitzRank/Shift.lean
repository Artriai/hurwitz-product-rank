import HurwitzRank.Critical

/-! Invert the finite Fourier transform; combine both parities to transport
a Hurwitz value by a simultaneous shift of its numerator and scaling. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open ZMod DirichletCharacter HurwitzZeta
namespace HurwitzRank

variable {q k : ℕ} [NeZero q]

theorem X_inverse (hk : 2 ≤ k) (a : U q) :
    X k a = ((q : ℂ)^k / q.totient) * ∑ χ : Chi q, χ (a⁻¹).val * L k χ := by
  have hφ : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have H : (∑ χ : Chi q, χ (a⁻¹).val * ∑ b : U q, χ b.val * X k b) =
      (q.totient:ℂ) * X k a := by
    simp only [Finset.mul_sum,← mul_assoc,← ZMod.inv_coe_unit]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_char_inv_mul_char_eq ℂ a.isUnit, Units.val_inj]
    simp [ite_mul]
  simp_rw [L_eq hk,mul_left_comm _ (((q:ℂ)^k)⁻¹),← Finset.mul_sum, H]
  field_simp

omit [NeZero q] in
theorem twist_bij (σ : ℂ ≃+* ℂ) : Function.Bijective (twist σ : Chi q → Chi q) := by
  have h (σ : ℂ ≃+* ℂ) (χ : Chi q) : twist σ.symm (twist σ χ) = χ := by
    rw [MulChar.ext_iff]
    intro a
    simp only [twist_apply,RingEquiv.symm_apply_apply]
  exact ⟨Function.LeftInverse.injective (h σ), fun χ => ⟨twist σ.symm χ,h σ.symm χ⟩⟩

namespace Move
variable (m : Move)

theorem rel_L (hk : 2 ≤ k) (χ : Chi q) (hu : IsUnit (m.u : ZMod q))
    (hσ : ∀ a : ZMod q, m.σ (stdAddChar a) = stdAddChar ((m.u : ZMod q)*a)) :
    m.Rel (L k χ) (goalL m.σ m.u m.t k χ) := by
  by_cases hp : χ (-1) = (-1 : ℂ)^k
  · exact m.rel_critical hk χ hp hu hσ
  have h : (χ (-1))^2 = ((-1:ℂ)^k)^2 := by
    rw [←map_pow,pow_right_comm]
    simp
  apply m.rel_noncritical hk χ _ hu
  rw [(sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left hp]
  have e : (-1:ℂ)^k = (-1:ℂ)^(k-1) * (-1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [e]
  ring

theorem rel_X (hk : 2 ≤ k) (a b : U q) (hu : (m.u : ZMod q) = b.val)
    (hσ : ∀ j : ZMod q, m.σ (stdAddChar j) = stdAddChar ((m.u : ZMod q)*j)) :
    m.Rel (X k a) (m.t^k * X k (b*a)) := by
  have hc : m.Rel ((q : ℂ)^k / q.totient) ((q : ℂ)^k / q.totient) := by
    simpa only [map_div₀,map_pow,map_natCast] using
      Rel.alg m (qbar.div_mem (pow_mem (qbar.natCast_mem q) k) (qbar.natCast_mem q.totient))
  have H : (∑ χ : Chi q, m.σ (χ (a⁻¹).val) * goalL m.σ m.u m.t k χ) =
      m.t^k * ∑ χ : Chi q, χ ((b*a)⁻¹).val * L k χ := by
    rw [Finset.mul_sum]
    refine Fintype.sum_bijective _ (twist_bij m.σ) _ _ fun χ => ?_
    have he : χ (b⁻¹).val = (χ b.val)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←map_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,map_one]
    rw [goalL,hu,mul_inv_rev,Units.val_mul,twist_apply,map_mul χ,map_mul m.σ,he,map_inv₀]
    ring
  rw [X_inverse hk a,X_inverse hk (b*a),mul_left_comm (m.t^k),← H]
  apply hc.mul
  refine Rel.sum _ _ _ fun χ _ => ?_
  exact (Rel.alg m (character_alg χ _)).mul (m.rel_L hk χ (hu.symm ▸ b.isUnit) hσ)

end Move
end HurwitzRank
