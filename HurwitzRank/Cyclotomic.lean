import HurwitzRank.Orbit
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-! The subgroup H is represented by the image of the cyclotomic character
on all complex automorphisms over K.  This gives the same restrictions as
the Galois group at the least common multiple, without choosing that lcm. -/
noncomputable section
open OAI.NumberTheory.Transcendence ZMod DirichletCharacter
namespace HurwitzRank

variable (K : Type) [Field K] [Algebra K ℂ]

def cyc (q : ℕ) [NeZero q] : Aut K →* U q :=
  (modularCyclotomicCharacter ℂ (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).card_rootsOfUnity).comp
    (MulSemiringAction.toRingAut (Aut K) ℂ)

variable {K} {q d : ℕ} [NeZero q] [NeZero d]

theorem cyc_spec (σ : Aut K) (z : ℂ) (hz : z ^ q = 1) : σ z = z ^ (cyc K q σ).val.val :=
  modularCyclotomicCharacter.spec ℂ (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).card_rootsOfUnity
    σ.toRingEquiv (rootsOfUnity.mkOfPowEq z hz).property

theorem cyc_char (σ : Aut K) (a : ZMod q) :
    σ (stdAddChar a) = stdAddChar ((cyc K q σ).val * a) := by
  have h := roots_action (dvd_refl q) σ.toRingEquiv (cyc K q σ).val.val (cyc_spec σ) a
  rw [natCast_zmod_val] at h
  exact h

theorem cyc_cast (h : d ∣ q) (σ : Aut K) : ((cyc K q σ).val.cast : ZMod d) = (cyc K d σ).val := by
  apply injective_stdAddChar
  have he := roots_action h σ.toRingEquiv (cyc K q σ).val.val (cyc_spec σ) 1
  change σ (stdAddChar (1 : ZMod d)) = _ at he
  rw [cyc_char,mul_one,mul_one] at he
  rw [← natCast_zmod_val (cyc K q σ).val,cast_natCast h,he]

abbrev WeightChar (K : Type) [Field K] [Algebra K ℂ] := Aut K →* qbar

def cut (K : Type) [Field K] [Algebra K ℂ] (χ : Chi q) : WeightChar K where
  toFun σ := ⟨χ (cyc K q σ).val, character_alg _ _⟩
  map_one' := Subtype.ext (by simp)
  map_mul' σ τ := Subtype.ext (by simp [map_mul])

theorem cut_apply (χ : Chi q) (σ : Aut K) : (cut K χ σ : ℂ) = χ (cyc K q σ).val := rfl

theorem cut_level (h : d ∣ q) (χ : Chi d) : cut K (changeLevel h χ) = cut K χ := by
  ext σ : 1
  apply Subtype.ext
  rw [cut_apply,cut_apply,changeLevel_eq_cast_of_dvd,cyc_cast h]

theorem cut_one : cut K (1 : Chi q) = 1 := by
  ext σ : 1
  apply Subtype.ext
  rw [cut_apply]
  exact MulChar.one_apply_coe _

theorem cut_mul (χ ψ : Chi q) : cut K (χ * ψ) = cut K χ * cut K ψ := by
  ext σ : 1
  apply Subtype.ext
  rfl

theorem cut_inv (χ : Chi q) (σ : Aut K) :
    (cut K χ σ⁻¹ : ℂ) = (χ (cyc K q σ).val)⁻¹ := by
  rw [cut_apply,map_inv]
  apply eq_inv_of_mul_eq_one_left
  rw [←map_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,map_one]

end HurwitzRank
