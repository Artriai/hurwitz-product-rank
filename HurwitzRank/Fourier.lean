import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Injectivity of the matrix of translates of products of Hurwitz values.
This part does not depend on any transcendence input. -/
noncomputable section
open ZMod DirichletCharacter HurwitzZeta
namespace HurwitzRank

abbrev U (q : ℕ) := (ZMod q)ˣ
abbrev Chi (q : ℕ) := DirichletCharacter ℂ q

def X (k : ℕ) {q : ℕ} [NeZero q] (a : U q) : ℂ :=
  hurwitzZeta (ZMod.toAddCircle a.val) k

def L (k : ℕ) {q : ℕ} (χ : Chi q) : ℂ := LSeries (fun m => χ m) k

lemma re_gt_one {k : ℕ} (hk : 2 ≤ k) : 1 < (k : ℂ).re := by
  rw [Complex.natCast_re]; exact_mod_cast hk

lemma L_eq {k q : ℕ} [NeZero q] (hk : 2 ≤ k) (χ : Chi q) :
    L k χ = ((q : ℂ)^k)⁻¹ * ∑ a : U q, χ a.val * X k a := by
  rw [L, ← LFunction_eq_LSeries χ (re_gt_one hk), LFunction, Complex.cpow_neg,
    Complex.cpow_natCast]
  congr 1
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
  intro i hi
  have h : ¬ IsUnit i := fun h => hi ⟨h.unit, h.unit_spec⟩
  rw [χ.map_nonunit h,zero_mul]

lemma Xsum_ne {k q : ℕ} [NeZero q] (hk : 2 ≤ k) (χ : Chi q) :
    ∑ a : U q, χ a.val * X k a ≠ 0 := by
  have h : L k χ ≠ 0 := LSeries_ne_zero_of_one_lt_re χ (re_gt_one hk)
  rw [L_eq hk χ] at h
  exact (mul_ne_zero_iff.mp h).2

lemma Xtranslate {k q : ℕ} [NeZero q] (χ : Chi q) (a : U q) :
    (∑ u : U q, χ u.val * X k (u*a)) =
      χ (a⁻¹).val * ∑ v : U q, χ v.val * X k v := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun u => ?_
  change _ = χ (a⁻¹).val * (χ (u*a).val * X k (u*a))
  rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_left_comm, inv_mul_cancel, mul_one]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ i, NeZero (q i)]

abbrev Grid (q : ι → ℕ) := ∀ i, U (q i)
abbrev Dual (q : ι → ℕ) := ∀ i, Chi (q i)
def Xprod (k : ι → ℕ) (a : Grid q) : ℂ := ∏ i, X (k i) (a i)

def pairing (χ : Dual q) (a : Grid q) : ℂ := ∏ i, χ i (a i).val

lemma tensor_orthogonality (a b : Grid q) :
    ∑ χ : Dual q, pairing χ a⁻¹ * pairing χ b =
      if a=b then ∏ i, ((q i).totient : ℂ) else 0 := by
  simp only [pairing, ← Finset.prod_mul_distrib, Pi.inv_apply, ← ZMod.inv_coe_unit]
  rw [← Fintype.prod_sum (fun (i : ι) (χ : Chi (q i)) =>
    χ (a i).val⁻¹ * χ (b i).val)]
  simp_rw [sum_char_inv_mul_char_eq ℂ (Units.isUnit _), Units.val_inj]
  by_cases hab : a = b
  · simp [hab]
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem tensor_injective (c : Grid q → ℂ)
    (hc : ∀ χ : Dual q, ∑ a : Grid q, c a * pairing χ a⁻¹ = 0) :
    ∀ a, c a = 0 := by
  intro b
  have h : ∑ χ : Dual q, (∑ a : Grid q, c a * pairing χ a⁻¹) * pairing χ b = 0 := by
    simp [hc]
  simp only [Finset.sum_mul,mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.mul_sum, tensor_orthogonality] at h
  have hn : ∏ i, ((q i).totient : ℂ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr ?_
    exact (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  simpa [mul_ite,hn] using h

theorem translated_injective {k : ι → ℕ} (hk : ∀ i, 2 ≤ k i)
    (c : Grid q → ℂ) (hc : ∀ u : Grid q, ∑ a, c a * Xprod k (u*a) = 0) :
    ∀ a, c a = 0 := by
  apply tensor_injective c
  intro χ
  let W := ∏ i, ∑ v : U (q i), χ i v.val * X (k i) v
  have hw : W ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Xsum_ne (hk i) (χ i)
  have h (a : Grid q) : ∑ u : Grid q, pairing χ u * Xprod k (u*a) =
      pairing χ a⁻¹ * W := by
    simp only [Xprod, pairing, Pi.mul_apply, Pi.inv_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : ι) (u : U (q i)) =>
      χ i u.val * X (k i) (u*a i))]
    simp_rw [Xtranslate, Finset.prod_mul_distrib]
    rfl
  have h0 : ∑ u : Grid q, pairing χ u * (∑ a, c a * Xprod k (u*a)) = 0 := by simp [hc]
  simp only [Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  simp_rw [mul_left_comm (pairing χ _) (c _), ← Finset.mul_sum, h,
    ← mul_assoc, ← Finset.sum_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_right hw

end HurwitzRank
