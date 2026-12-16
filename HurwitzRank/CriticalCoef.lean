import HurwitzRank.Cyclotomic
import HurwitzRank.TwistedMonomials

/-! The algebraic scalar of a critical L-value and its Galois covariance. -/
noncomputable section
open OAI.NumberTheory.Transcendence
open ZMod DirichletCharacter
namespace HurwitzRank

variable {q k : ℕ} [NeZero q] {K : Type} [Field K] [Algebra K ℂ]

def critcoef (hk : 2 ≤ k) (χ : Chi q) : ℂ :=
  (2:ℂ)⁻¹ * ∑ j, amp χ j * ((paired_rat hk (-j)).choose:ℂ)

theorem crit_alg (hk : 2 ≤ k) (χ : Chi q) : critcoef hk χ ∈ qbar := by
  apply qbar.mul_mem (qbar.inv_mem (by simp))
  exact sum_mem fun j _ => qbar.mul_mem (amp_alg _ _) (qbar.algebraMap_mem _)

theorem crit_val (hk : 2 ≤ k) (χ : Chi q) (hp : χ (-1) = (-1 : ℂ)^k) :
    L k χ = critcoef hk χ * tatePeriod^k := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [paired_L hk χ hp,critcoef,←mul_assoc,←mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [(paired_rat hk (-j)).choose_spec]
  ring

theorem crit_move (hk : 2 ≤ k) (χ : Chi q) (σ : Aut K) :
    σ (critcoef hk (twist σ.symm.toRingEquiv χ)) =
      (cut K χ σ⁻¹:ℂ) * critcoef hk χ := by
  let m : Move := ⟨σ.toRingEquiv,(cyc K q σ).val.val,1⟩
  have hu : (m.u : ZMod q) = (cyc K q σ).val := natCast_zmod_val _
  have hs (a : ZMod q) : m.σ (stdAddChar a) = stdAddChar ((m.u:ZMod q)*a) := by
    rw [hu]; exact cyc_char σ a
  have he (j : ZMod q) :
      σ (amp (twist σ.symm.toRingEquiv χ) j) = (cut K χ σ⁻¹:ℂ) * amp χ j := by
    have h := m.amp_twist (twist σ.symm.toRingEquiv χ)
      (show IsUnit (m.u:ZMod q) by rw [hu]; exact Units.isUnit _) hs j
    change σ (amp _ j) = (σ (twist σ.symm.toRingEquiv χ m.u))⁻¹ *
      amp (twist σ.symm.toRingEquiv.symm (twist σ.symm.toRingEquiv χ)) j at h
    rw [hu,twist_back,twist_apply] at h
    rw [cut_inv]
    exact h.trans (by change (σ (σ.symm _))⁻¹ * _ = _; rw [AlgEquiv.apply_symm_apply])
  simp only [critcoef,map_mul,map_inv₀,map_ofNat,map_sum,map_ratCast,he]
  rw [mul_left_comm (cut K χ σ⁻¹:ℂ)]
  simp only [Finset.mul_sum,mul_assoc]

end HurwitzRank
