import HurwitzRank.Rank

/-! Reattach the noncritical labels to the restricted critical character.
For fixed degree vector, equality of the last entry is equivalent to equality
of the *full* characters on the diagonal subgroup. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open ZMod DirichletCharacter Finset
namespace HurwitzRank

variable {K : Type} [Field K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

def diagonal (q : ι → ℕ) [∀ i, NeZero (q i)] (σ : Aut K) : Grid q :=
  fun i => cyc K (q i) σ

def labelAt (σ : Aut K) : Label → ℂ :=
  Sum.elim (fun i => (cut K i.χ σ : ℂ)) (fun _ => 1)

theorem factor_cut {p n : ℕ} [NeZero p] (hn : 2 ≤ n) (χ : Chi p) (σ : Aut K) :
    χ (cyc K p σ).val =
      (rowC K n χ σ:ℂ) * mon (labelAt σ) (rowD hn χ) := by
  classical
  by_cases h : Critical n χ
  · simp only [rowD,rowC,h,dite_true,ite_true,mon_single,cut_apply]
    change _ = _ * (1:ℂ)^n
    rw [one_pow,mul_one]
  · simp only [rowD,rowC,h,dite_false,ite_false,mon_single,MonoidHom.one_apply,
      IntermediateField.coe_one,one_mul,pow_one]
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    change _ = (cut K χ.primitiveCharacter σ : ℂ)
    rw [←cut_level χ.conductor_dvd_level,changeLevel_primitiveCharacter,cut_apply]

omit [∀ i, NeZero (q i)] in
theorem pairing_ne (χ : Dual q) (a : Grid q) : pairing χ a ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => ((a i).isUnit.map (χ i)).ne_zero

theorem pairing_diag (hk : ∀ i, 2 ≤ k i) (χ : Dual q) (σ : Aut K) :
    pairing χ (diagonal q σ) =
      ((sig K hk χ).2 σ : ℂ) * mon (labelAt σ) (sig K hk χ).1 := by
  simp only [pairing,diagonal,sig,MonoidHom.finsetProd_apply,mon_sum]
  rw [show (↑(∏ i, rowC K (k i) (χ i) σ) : ℂ) =
    ∏ i, (rowC K (k i) (χ i) σ : ℂ) from map_prod (algebraMap qbar ℂ) _ _,
    ←Finset.prod_mul_distrib]
  exact prod_congr rfl fun i _ => factor_cut (hk i) _ _

theorem sig_eq_iff (hk : ∀ i, 2 ≤ k i) (χ ψ : Dual q) :
    sig K hk χ = sig K hk ψ ↔
    (∑ i, rowD (hk i) (χ i)) = (∑ i, rowD (hk i) (ψ i)) ∧
    (∀ σ : Aut K, pairing χ (diagonal q σ) = pairing ψ (diagonal q σ)) := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, fun σ => ?_⟩
    rw [pairing_diag hk,pairing_diag hk,h]
  · rintro ⟨hd,hχ⟩
    change (sig K hk χ).1 = (sig K hk ψ).1 at hd
    refine Prod.ext hd ?_
    ext σ : 1
    apply Subtype.ext
    have h := hχ σ
    have hz := pairing_ne ψ (diagonal q σ)
    rw [pairing_diag hk] at hz
    rw [pairing_diag hk,pairing_diag hk,hd] at h
    exact mul_right_cancel₀ (mul_ne_zero_iff.mp hz).2 h

end HurwitzRank
