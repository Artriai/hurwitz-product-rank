import HurwitzRank.TwistedMonomials
import HurwitzRank.Cyclotomic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Encode the Tate exponent and primitive-label multiset in one finitely
supported exponent vector (at inr () and the inl labels), and the restricted
critical character as a function on Aut(ℂ/K). -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open Finset Module Submodule
namespace HurwitzRank

abbrev Signature (K : Type) [Field K] [Algebra K ℂ] := Degree × WeightChar K
variable {K : Type} [Field K] [Algebra K ℂ]

def mark (i : Signature K) (σ : Aut K) : ℂ :=
  (i.2 σ⁻¹ : ℂ) * mon (moved σ.toRingEquiv) i.1

theorem mark_independent (ha : AlgebraicIndependent qbar periods) :
    LinearIndependent qbar (mark (K := K)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  let t := s.filter (fun j => j.1 = i.1)
  have hi' : i ∈ t := mem_filter.mpr ⟨hi,rfl⟩
  have he (σ : Aut K) : ∑ j ∈ t, c j * j.2 σ = 0 := by
    have h := congrFun hc σ⁻¹
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,mark,inv_inv] at h
    simp only [Algebra.smul_def,←mul_assoc] at h
    have hp : (∑ j ∈ s, MvPolynomial.monomial j.1 (c j * j.2 σ)) = 0 := by
      apply (algebraicIndependent_iff_injective_aeval.mp (moved_independent ha (σ⁻¹).toRingEquiv))
      simp only [map_sum,map_zero,MvPolynomial.aeval_monomial,map_mul]
      exact h
    have H := congrArg (fun p : MvPolynomial Label qbar => p.coeff i.1) hp
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at H
    rw [← Finset.sum_filter] at H
    exact H
  have hj : Function.Injective (fun j : t => j.val.2) := by
    intro a b hab
    exact Subtype.ext (Prod.ext ((mem_filter.mp a.property).2.trans
      (mem_filter.mp b.property).2.symm) hab)
  have hli := (linearIndependent_monoidHom (Aut K) qbar).comp _ hj
  refine Fintype.linearIndependent_iff.mp hli (fun j => c j.val) ?_ ⟨i,hi'⟩
  funext σ
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Function.comp_apply,smul_eq_mul]
  exact (Finset.sum_coe_sort t (fun j => c j * j.2 σ)).trans (he σ)

theorem mark_finrank {I : Type} [Finite I] (ha : AlgebraicIndependent qbar periods)
    (f : I → Signature K) :
    finrank qbar (span qbar (Set.range (mark ∘ f))) = Nat.card (Set.range f) := by
  classical
  let _ := Fintype.ofFinite (Set.range f)
  have he : Set.range (mark ∘ f) = Set.range (mark ∘ (Subtype.val : Set.range f → _)) := by
    rw [Set.range_comp,Set.range_comp,Subtype.range_val]
  rw [he,finrank_span_eq_card ((mark_independent ha).comp _ Subtype.val_injective),
    Nat.card_eq_fintype_card]

theorem mark_bound {I : Type} [Finite I] (f : I → Signature K) :
    finrank qbar (span qbar (Set.range (mark ∘ f))) ≤ Nat.card (Set.range f) := by
  classical
  let _ := Fintype.ofFinite (Set.range f)
  have he : Set.range (mark ∘ f) = Set.range (mark ∘ (Subtype.val : Set.range f → _)) := by
    rw [Set.range_comp,Set.range_comp,Subtype.range_val]
  rw [he,Nat.card_eq_fintype_card]
  exact finrank_range_le_card _

end HurwitzRank
