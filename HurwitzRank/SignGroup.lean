import HurwitzRank.Relation
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Coset.Card
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Pi

/-! The second condition of Theorem 5 is equality with the subgroup generated
by the diagonal cyclotomic action and the specified signs. -/
noncomputable section
open ZMod Finset
namespace HurwitzRank
variable {K : Type} [Field K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ι → ℕ}

def evenSeparated (q k : ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → k i = k j → Even (k i) → Nat.gcd (q i) (q j) ≤ 2

def flipWeight (q k : ι → ℕ) (w : ℕ) : Grid q :=
  fun i => if k i = w then -1 else 1

def generators (K : Type) [Field K] [Algebra K ℂ] (q k : ι → ℕ) [∀ i, NeZero (q i)] :
    Set (Grid q) :=
  {g | (∃ σ : Aut K, g = diagonal q σ) ∨
    (∃ i, Even (k i) ∧ g = Pi.mulSingle i (-1)) ∨
    (∃ w, Odd w ∧ g = flipWeight q k w)}

def signGroup (K : Type) [Field K] [Algebra K ℂ] (q k : ι → ℕ) [∀ i, NeZero (q i)] :
    Subgroup (Grid q) := Subgroup.closure (generators K q k)

def pairHom (χ : Dual q) : Grid q →* ℂ where
  toFun := pairing χ
  map_one' := by simp [pairing]
  map_mul' := by intro x y; simp [pairing,Finset.prod_mul_distrib]

omit [DecidableEq ι] in
theorem pairing_one (g : Grid q) : pairing (1 : Dual q) g = 1 := by simp [pairing]

omit [DecidableEq ι] in
theorem pairing_mul (χ ψ : Dual q) (g : Grid q) :
    pairing (χ*ψ) g = pairing χ g * pairing ψ g := by
  simp [pairing,Finset.prod_mul_distrib]

theorem pairing_single (χ : Dual q) (i : ι) (x : U (q i)) :
    pairing χ (Pi.mulSingle i x) = χ i x.val := by
  unfold pairing
  rw [Fintype.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j h
    rw [Pi.mulSingle_eq_of_ne h,Units.val_one,map_one]

theorem single_pairing [∀ i, NeZero (q i)] (i : ι) (χ : Chi (q i)) (g : Grid q) :
    pairing (Pi.mulSingle i χ) g = χ (g i).val := by
  unfold pairing
  rw [Fintype.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j h
    rw [Pi.mulSingle_eq_of_ne h]
    exact MulChar.one_apply_coe _

theorem pairing_ext {χ ψ : Dual q} (h : ∀ g, pairing χ g = pairing ψ g) : χ = ψ := by
  funext i
  rw [MulChar.ext_iff]
  intro a
  simpa only [pairing_single] using h (Pi.mulSingle i a)

theorem separate_subgroup [∀ i, NeZero (q i)] (H : Subgroup (Grid q)) (hH : H ≠ ⊤) :
    ∃ χ : Dual q, χ ≠ 1 ∧ ∀ g ∈ H, pairing χ g = 1 := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : Grid q, a ∉ H := by
    by_contra! h
    exact hH (eq_top_iff.mpr fun g _ => h g)
  have h : QuotientGroup.mk a ≠ (1 : Grid q ⧸ H) := mt (QuotientGroup.eq_one_iff _).mp ha
  have : Finite (Grid q ⧸ H) := Finite.of_surjective (QuotientGroup.mk' H)
    (QuotientGroup.mk'_surjective H)
  have : NeZero ((Monoid.exponent (Grid q ⧸ H)):ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite (G := Grid q ⧸ H))⟩
  obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Grid q ⧸ H) ℂ h
  let f := φ.comp (QuotientGroup.mk' H)
  let χ : Dual q := fun i => MulChar.ofUnitHom
    (f.comp (MonoidHom.mulSingle (fun i => U (q i)) i))
  have he (g : Grid q) : pairing χ g = (f g : ℂ) := by
    simp only [pairing,χ,MulChar.ofUnitHom_coe,MonoidHom.comp_apply,
      MonoidHom.mulSingle_apply]
    rw [←Units.coe_prod,←map_prod,Finset.univ_prod_mulSingle]
  refine ⟨χ,fun hχ => hφ ?_,fun g hg => ?_⟩
  · apply Units.ext
    change (f a:ℂ) = 1
    rw [←he,hχ,pairing_one]
  · rw [he]
    change (φ (QuotientGroup.mk g) : ℂ) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hg,map_one,Units.val_one]

end HurwitzRank
