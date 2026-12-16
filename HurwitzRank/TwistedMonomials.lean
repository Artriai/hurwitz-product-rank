import HurwitzRank.Shift
import OAI.NumberTheory.Transcendence.Fields.Core
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Basic

/-! The permutation of formal variables at each component of the descent. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open DirichletCharacter
namespace HurwitzRank

theorem twist_back (σ : ℂ ≃+* ℂ) {q : ℕ} (χ : Chi q) :
    twist σ.symm (twist σ χ) = χ := by
  rw [MulChar.ext_iff]
  intro a
  simp

theorem twist_conductor (σ : ℂ ≃+* ℂ) {q : ℕ} (χ : Chi q) :
    (twist σ χ).conductor = χ.conductor := by
  suffices h : (twist σ χ).conductorSet = χ.conductorSet by
    rw [conductor,conductor,h]
  ext d
  constructor
  · rintro ⟨hd,ψ,hψ⟩
    refine ⟨hd,twist σ.symm ψ,?_⟩
    rw [←twist_level,←hψ,twist_back]
  · rintro ⟨hd,ψ,hψ⟩
    exact ⟨hd,twist σ ψ,by rw [hψ,twist_level]⟩

def twistIndex (σ : ℂ ≃+* ℂ) (i : DLIndex) : DLIndex :=
  ⟨i.n,i.N,twist σ i.χ,i.two_le,i.positive,(twist_conductor σ _).trans i.prim,by
    rw [twist_apply,i.parity,map_pow,map_neg,map_one]⟩

theorem twistIndex_inj (σ : ℂ ≃+* ℂ) : Function.Injective (twistIndex σ) := by
  apply Function.LeftInverse.injective (g := twistIndex σ.symm)
  intro i
  rcases i with ⟨n,N,χ,hn,hN,hp,he⟩
  simp only [twistIndex,twist_back]

def moved (σ : ℂ ≃+* ℂ) : Label → ℂ :=
  σ ∘ periods ∘ Sum.map (twistIndex σ.symm) id

abbrev Degree := Label →₀ ℕ

def mon (v : Label → ℂ) (d : Degree) : ℂ := d.prod fun i e => (v i)^e

theorem mon_single (v : Label → ℂ) (i : Label) (e : ℕ) :
    mon v (Finsupp.single i e) = (v i)^e :=
  Finsupp.prod_single_index (pow_zero _)

theorem mon_sum {I : Type} [Fintype I] (v : Label → ℂ) (d : I → Degree) :
    mon v (∑ i, d i) = ∏ i, mon v (d i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [mon]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,←ih]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)

theorem moved_independent (ha : AlgebraicIndependent qbar periods) (σ : ℂ ≃+* ℂ) :
    AlgebraicIndependent qbar (moved σ) := by
  have hℚ := (Algebra.IsAlgebraic.algebraicIndependent_iff ℚ qbar).mpr ha
  apply (Algebra.IsAlgebraic.algebraicIndependent_iff ℚ qbar).mp
  have he : ∀ r : ℚ, σ.toRingHom (algebraMap ℚ ℂ r) =
      algebraMap ℚ ℂ (RingEquiv.refl ℚ r) := by simp
  exact (IntermediateField.ai_ringHom_iff σ.toRingHom (RingEquiv.refl ℚ) he).mpr
    (hℚ.comp _ (Sum.map_injective.mpr ⟨twistIndex_inj σ.symm,Function.injective_id⟩))

theorem mon_independent {v : Label → ℂ} (ha : AlgebraicIndependent qbar v) :
    LinearIndependent qbar (mon v) := by
  have h := (MvPolynomial.basisMonomials Label qbar).linearIndependent.map'
    (MvPolynomial.aeval v).toLinearMap (LinearMap.ker_eq_bot.mpr
      (algebraicIndependent_iff_injective_aeval.mp ha))
  rw [MvPolynomial.coe_basisMonomials] at h
  simp only [Function.comp_def,AlgHom.toLinearMap_apply,MvPolynomial.aeval_monomial,
    map_one,one_mul] at h
  exact h

end HurwitzRank
