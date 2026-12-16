import HurwitzRank.Transport

/-! Primitivation, Euler factors, and transfer of noncritical L-values. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open ZMod DirichletCharacter HurwitzZeta

namespace HurwitzRank
variable {q d k : ℕ}

theorem character_alg [NeZero q] (χ : Chi q) (a : ZMod q) : χ a ∈ qbar := by
  by_cases ha : IsUnit a
  · obtain ⟨u,rfl⟩ := ha
    apply IsIntegral.of_pow (orderOf_pos u)
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    exact isIntegral_one
  · rw [χ.map_nonunit ha]
    exact qbar.zero_mem

theorem twist_level (σ : ℂ ≃+* ℂ) (h : d ∣ q) (χ : Chi d) :
    twist σ (changeLevel h χ) = changeLevel h (twist σ χ) := by
  rw [MulChar.ext_iff]
  intro a
  rw [twist_apply, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd, twist_apply]

theorem change_level_nat [NeZero q] (h : d ∣ q) (χ : Chi d) {u : ℕ}
    (hu : IsUnit (u : ZMod q)) :
    changeLevel h χ u = χ u := by
  have H := changeLevel_eq_cast_of_dvd χ h hu.unit
  rw [hu.unit_spec, cast_natCast h] at H
  exact H

theorem change_level_neg (h : d ∣ q) (χ : Chi d) :
    changeLevel h χ (-1) = χ (-1) := by
  have e := changeLevel_eq_cast_of_dvd χ h (-1)
  rwa [Units.val_neg, Units.val_one, cast_neg h, cast_one h] at e

def euler (k q : ℕ) (χ : Chi d) : ℂ :=
  ∏ p ∈ q.primeFactors, (1 - χ p * ((p : ℂ)^k)⁻¹)

lemma euler_alg [NeZero d] (χ : Chi d) : euler k q χ ∈ qbar := by
  refine prod_mem fun p _ => qbar.sub_mem qbar.one_mem ?_
  exact qbar.mul_mem (character_alg χ _) (qbar.inv_mem (pow_mem (qbar.natCast_mem _) _))

lemma twist_euler (σ : ℂ ≃+* ℂ) (χ : Chi d) :
    σ (euler k q χ) = euler k q (twist σ χ) := by
  simp only [euler,map_prod,map_sub,map_one,map_mul,map_inv₀,map_pow,map_natCast,twist_apply]

lemma L_lift [NeZero q] (hk : 2 ≤ k) (h : d ∣ q) (χ : Chi d) :
    L k (changeLevel h χ) = L k χ * euler k q χ := by
  simpa only [L,euler,Complex.cpow_neg,Complex.cpow_natCast] using
    LSeries_changeLevel h χ (re_gt_one hk)

namespace Move
variable [NeZero q] (m : Move)

theorem rel_induced (hk : 2 ≤ k) (h : d ∣ q) (χ : Chi d) (hd : 0 < d)
    (hχ : χ.IsPrimitive) (hp : χ (-1) = (-1) ^ (k-1)) (hu : IsUnit (m.u : ZMod q)) :
    m.Rel (L k (changeLevel h χ)) (goalL m.σ m.u m.t k (changeLevel h χ)) := by
  let i : DLIndex := ⟨k,d,χ,hk,hd,hχ,hp⟩
  have hi : m.Rel (L k χ) (goalL m.σ m.u m.t k χ) := Rel.primitive m i
  have : NeZero d := ⟨hd.ne'⟩
  rw [L_lift hk,goalL,change_level_nat h χ hu,twist_level,L_lift hk,← mul_assoc]
  rw [← twist_euler]
  exact hi.mul (Rel.alg m (euler_alg χ))

theorem rel_noncritical (hk : 2 ≤ k) (χ : Chi q)
    (hp : χ (-1) = (-1) ^ (k-1)) (hu : IsUnit (m.u : ZMod q)) :
    m.Rel (L k χ) (goalL m.σ m.u m.t k χ) := by
  have hp' : χ.primitiveCharacter (-1) = (-1) ^ (k-1) := by
    rw [← change_level_neg χ.conductor_dvd_level, changeLevel_primitiveCharacter,hp]
  have h := m.rel_induced hk χ.conductor_dvd_level χ.primitiveCharacter
    (Nat.pos_of_ne_zero χ.conductor_ne_zero) χ.primitiveCharacter_isPrimitive hp' hu
  rwa [changeLevel_primitiveCharacter] at h

end Move
end HurwitzRank
