import HurwitzRank.MainProof
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Galois descent without choosing an auxiliary cyclotomic field.
The rank over K of finitely many complex numbers equals the rank, over the
algebraic numbers, of their functions on Aut(ℂ/K). -/
noncomputable section
open OAI.NumberTheory.Transcendence
open Finset Module Submodule
namespace HurwitzRank

abbrev Aut (K : Type) [Field K] [Algebra K ℂ] := ℂ ≃ₐ[K] ℂ
def orbit (K : Type) [Field K] [Algebra K ℂ] (x : ℂ) : Aut K → ℂ := fun σ => σ x

variable {I : Type} {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem vanish_orbit {x : I → ℂ} (h : LinearIndependent K x) (s : Finset I) :
    ∀ c : I → ℂ, (∀ σ : Aut K, ∑ i ∈ s, c i * σ (x i) = 0) → ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hc i hi
    by_contra hci
    let b : I → ℂ := fun j => (c i)⁻¹ * c j
    have hb : ∀ σ : Aut K, ∑ j ∈ s, b j * σ (x j) = 0 := by
      intro σ
      simp only [b,mul_assoc,← Finset.mul_sum,hc,mul_zero]
    have hbi : b i = 1 := inv_mul_cancel₀ hci
    have fixed (j : I) (hj : j ∈ s) (τ : Aut K) : τ (b j) = b j := by
      let z : I → ℂ := fun l => τ (b l) - b l
      have hzi : z i = 0 := by simp [z,hbi]
      have hz (σ : Aut K) : ∑ l ∈ s.erase i, z l * σ (x l) = 0 := by
        rw [sum_erase_eq_sub hi,hzi,zero_mul,sub_zero]
        have he := congrArg τ (hb (σ.trans τ.symm))
        simp only [map_sum,map_mul,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply,map_zero] at he
        simp only [z,sub_mul,sum_sub_distrib,he,hb,sub_zero]
      by_cases he : j = i
      · rw [he,hbi,map_one]
      exact sub_eq_zero.mp (ih (s.erase i) (erase_ssubset hi) z hz j (mem_erase.mpr ⟨he,hj⟩))
    have pre (j : I) : ∃ k : K, j ∈ s → algebraMap K ℂ k = b j := by
      by_cases hj : j ∈ s
      · obtain ⟨k,hk⟩ := (Fields.fixed_iff K (b j)).mp (fixed j hj)
        exact ⟨k,fun _ => hk⟩
      exact ⟨0,fun hj' => False.elim (hj hj')⟩
    choose d hd using pre
    have he : ∑ j ∈ s, d j • x j = 0 := by
      refine Eq.trans (b := ∑ j ∈ s, b j * (1 : Aut K) (x j)) ?_ (hb 1)
      refine sum_congr rfl fun j hj => ?_
      rw [Algebra.smul_def,hd _ hj]
      rfl
    have h0 := linearIndependent_iff'.mp h s d he i hi
    have hz := hd i hi
    rw [h0,map_zero,hbi] at hz
    exact zero_ne_one hz

theorem orbit_independent {x : I → ℂ} (h : LinearIndependent K x) :
    LinearIndependent qbar (orbit K ∘ x) := by
  have h' : LinearIndependent ℂ (orbit K ∘ x) := by
    rw [linearIndependent_iff']
    intro s c hc
    apply vanish_orbit h s c
    intro σ
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
      Function.comp_apply,orbit] using congrFun hc σ
  exact h'.restrict_scalars' qbar

theorem orbit_finrank (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    [Finite I] (x : I → ℂ) :
    finrank K (span K (Set.range x)) =
    finrank qbar (span qbar (Set.range (orbit K ∘ x))) := by
  classical
  obtain ⟨J,f,hf,hs,hi⟩ := exists_linearIndependent' K x
  have : Finite J := Finite.of_injective f hf
  let _ := Fintype.ofFinite J
  have hsub : span qbar (Set.range (orbit K ∘ (x ∘ f))) =
      span qbar (Set.range (orbit K ∘ x)) := by
    apply le_antisymm (span_mono (Set.range_comp_subset_range f (orbit K ∘ x)))
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    have hmem : x i ∈ span K (Set.range (x ∘ f)) := by
      rw [hs]
      exact subset_span (Set.mem_range_self i)
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).mp hmem
    apply (mem_span_range_iff_exists_fun qbar).mpr
    refine ⟨fun j => ⟨algebraMap K ℂ (c j),alg_coeff _⟩,?_⟩
    funext σ
    simp only [Finset.sum_apply,Function.comp_apply,orbit,Algebra.smul_def]
    rw [← hc]
    simp only [Algebra.smul_def,map_sum,map_mul,AlgEquiv.commutes,Function.comp_apply]
    rfl
  rw [← hs,← hsub,finrank_span_eq_card hi,finrank_span_eq_card (orbit_independent hi)]

end HurwitzRank
