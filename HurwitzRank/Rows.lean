import HurwitzRank.Signature
import HurwitzRank.CriticalCoef

/-! One-factor rows.  The critical coefficient is algebraic and transforms
by the restricted character; the Euler scalar is algebraic and the primitive
period supplies one noncritical exponent. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open ZMod DirichletCharacter
namespace HurwitzRank

variable {q k : ℕ} [NeZero q] {K : Type} [Field K] [Algebra K ℂ]

def NX (k : ℕ) (a : U q) : ℂ := ((q:ℂ)^k)⁻¹ * X k a

def Critical (k : ℕ) (χ : Chi q) : Prop := χ (-1) = (-1 : ℂ)^k

omit [NeZero q] in
theorem noncritical_parity (hk : 2 ≤ k) (χ : Chi q) (hp : ¬Critical k χ) :
    χ (-1) = (-1)^(k-1) := by
  have h : (χ (-1))^2 = ((-1:ℂ)^k)^2 := by
    rw [←map_pow,pow_right_comm]
    simp
  rw [(sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left hp]
  have e : (-1:ℂ)^k = (-1:ℂ)^(k-1) * (-1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [e]
  ring

def primitive (hk : 2 ≤ k) (χ : Chi q) (hp : ¬Critical k χ) : DLIndex :=
  ⟨k,χ.conductor,χ.primitiveCharacter,hk,Nat.pos_of_ne_zero χ.conductor_ne_zero,
    χ.primitiveCharacter_isPrimitive,by
      rw [←change_level_neg χ.conductor_dvd_level,changeLevel_primitiveCharacter]
      exact noncritical_parity hk χ hp⟩

open scoped Classical in
def rowD (hk : 2 ≤ k) (χ : Chi q) : Degree :=
  if h : Critical k χ then Finsupp.single (.inr ()) k
  else Finsupp.single (.inl (primitive hk χ h)) 1

open scoped Classical in
def rowC (K : Type) [Field K] [Algebra K ℂ] (k : ℕ) (χ : Chi q) : WeightChar K :=
  if Critical k χ then cut K χ else 1

open scoped Classical in
def rowB (hk : 2 ≤ k) (χ : Chi q) : ℂ :=
  if Critical k χ then critcoef hk χ else euler k q χ.primitiveCharacter

theorem rowB_alg (hk : 2 ≤ k) (χ : Chi q) : rowB hk χ ∈ qbar := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  unfold rowB
  split
  · exact crit_alg _ _
  · exact euler_alg _

theorem rowB_ne (hk : 2 ≤ k) (χ : Chi q) : rowB hk χ ≠ 0 := by
  have hz : L k χ ≠ 0 := LSeries_ne_zero_of_one_lt_re χ (re_gt_one hk)
  unfold rowB
  split
  · next he =>
      rw [crit_val hk _ he] at hz
      exact (mul_ne_zero_iff.mp hz).1
  · have h := L_lift hk χ.conductor_dvd_level χ.primitiveCharacter
    rw [changeLevel_primitiveCharacter] at h
    rw [h] at hz
    exact (mul_ne_zero_iff.mp hz).2

theorem transformed_NX (hk : 2 ≤ k) (χ : Chi q) (σ : Aut K) :
    (∑ a : U q, χ a.val * σ (NX k a)) = σ (L k (twist σ.symm.toRingEquiv χ)) := by
  rw [L_eq hk]
  simp only [NX,map_mul,map_inv₀,map_pow,map_natCast,map_sum,twist_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ = _ * (σ (σ.symm _) * _)
  rw [AlgEquiv.apply_symm_apply,mul_left_comm]

theorem moved_L (hk : 2 ≤ k) (χ : Chi q) (σ : Aut K) :
    σ (L k (twist σ.symm.toRingEquiv χ)) =
      rowB hk χ * mark (rowD hk χ,rowC K k χ) σ := by
  classical
  by_cases hp : Critical k χ
  · have he : twist σ.symm.toRingEquiv χ (-1) = (-1 : ℂ)^k := by
      rw [twist_apply,show χ (-1) = _ from hp,map_pow,map_neg,map_one]
    rw [crit_val hk _ he,map_mul,crit_move,map_pow]
    simp only [rowB,rowD,rowC,hp,ite_true,dite_true,mark,mon_single]
    change _ = _ * (_ * (σ tatePeriod)^k)
    rw [mul_comm (cut K χ σ⁻¹:ℂ),mul_assoc]
  · have h := L_lift hk χ.conductor_dvd_level (twist σ.symm.toRingEquiv χ.primitiveCharacter)
    rw [←twist_level,changeLevel_primitiveCharacter] at h
    rw [h,map_mul,←twist_euler]
    simp only [rowB,rowD,rowC,hp,ite_false,dite_false,mark,mon_single,pow_one,
      MonoidHom.one_apply,IntermediateField.coe_one,one_mul]
    change _ * σ (σ.symm _) = _ * σ (L k (twist σ.symm.toRingEquiv χ.primitiveCharacter))
    rw [AlgEquiv.apply_symm_apply,mul_comm]

end HurwitzRank
