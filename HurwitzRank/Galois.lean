import HurwitzRank.Fourier
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units

/-! Cyclotomic conjugation and the simultaneous choice of all residue shifts. -/
noncomputable section
open OAI.NumberTheory.Transcendence
open ZMod Polynomial IntermediateField Finset
namespace HurwitzRank

section
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
variable {N : ℕ} [NeZero N]

theorem realize (hK : Irreducible (cyclotomic N K)) (u : U N) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ x : ℂ, x^N = 1 → σ x = x^u.val.val := by
  let ζ := stdAddChar (1 : ZMod N)
  have hz : IsPrimitiveRoot ζ N := by
    constructor
    · simp [ζ,← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    · intro j hj
      dsimp only [ζ] at hj
      rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,
        ← (stdAddChar (N := N)).map_zero_eq_one, injective_stdAddChar.eq_iff] at hj
      exact (natCast_eq_zero_iff ..).mp hj
  have hζ : IsIntegral K ζ :=
    IsIntegral.of_pow (NeZero.pos N) (by rw [hz.pow_eq_one]; exact isIntegral_one)
  have hz' := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have hc : IsConjRoot K ζ (ζ ^ u.val.val) :=
    (hz.minpoly_eq_cyclotomic_of_irreducible hK).symm.trans
      (hz'.minpoly_eq_cyclotomic_of_irreducible hK)
  let w : {x // x ∈ (minpoly K ζ).aroots ℂ} :=
    ⟨ζ ^ u.val.val, (isConjRoot_iff_mem_minpoly_aroots hζ).mp hc⟩
  let f := (algHomAdjoinIntegralEquiv K hζ).symm w
  obtain ⟨σ,hσ⟩ := Fields.exists_extend_adjoin (Set.finite_singleton ζ) f
  have he : σ ζ = ζ ^ u.val.val :=
    (hσ (AdjoinSimple.gen K ζ)).trans (algHomAdjoinIntegralEquiv_symm_apply_gen K hζ w)
  refine ⟨σ, fun x hx => ?_⟩
  obtain ⟨i,_,rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  rw [map_pow,he,pow_right_comm]

omit [NeZero N] in
theorem roots_action {q : ℕ} [NeZero q] (hd : q ∣ N) (σ : ℂ ≃+* ℂ) (u : ℕ)
    (hσ : ∀ x : ℂ, x^N=1 → σ x = x^u) (a : ZMod q) :
    σ (stdAddChar a) = stdAddChar ((u : ZMod q)*a) := by
  have h : stdAddChar a ^ q = 1 := by
    simp [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  obtain ⟨d,hd⟩ := hd
  rw [hσ _ (by rw [hd,pow_mul,h,one_pow]), ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
end

variable {ι : Type} [Fintype ι] {q : ι → ℕ}

theorem choices (hq : Pairwise (fun i j => (q i).Coprime (q j))) (a : Grid q)
    [NeZero (∏ i, q i)] :
    ∃ u : U (∏ i, q i), ∀ i, (u.val.val : ZMod (q i)) = (a i).val := by
  let e := ZMod.prodEquivPi q hq
  let g : U (∏ i, q i) ≃* Grid q := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  obtain ⟨u, hu⟩ := g.surjective a
  refine ⟨u, fun i => ?_⟩
  have h : e u.val i = (a i).val := congrArg Units.val (congrFun hu i)
  have hn := map_natCast e u.val.val
  rw [natCast_zmod_val] at hn
  exact (congrFun hn i).symm.trans h

end HurwitzRank
