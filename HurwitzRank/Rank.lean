import HurwitzRank.Blocks
import HurwitzRank.Base

/-! Theorem 1, including the empty block and arbitrary finite lists of blocks.
There is no coprimality assumption in this file. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open Module Submodule
namespace HurwitzRank

section Lists
variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
variable {B : Type} [Fintype B] {I : B → Type} [∀ b, Fintype (I b)]
variable (q k : ∀ b, I b → ℕ) [∀ b i, NeZero (q b i)]

abbrev Rows := Σ b : B, Grid (q b)
abbrev Chars := Σ b : B, Dual (q b)
def values (a : Rows q) : ℂ := blockValue (k a.1) a.2
def signatures (hk : ∀ b i, 2 ≤ k b i) (χ : Chars q) : Signature K :=
  sig K (hk χ.1) χ.2

omit [NumberField K] [Fintype B] in
theorem total_span (hk : ∀ b i, 2 ≤ k b i) :
    span qbar (Set.range (orbit K ∘ values q k)) =
    span qbar (Set.range (mark ∘ signatures K q k hk)) := by
  classical
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨b,a⟩,rfl⟩
    exact (block_span_iff (q := q b) (hk b) (span qbar (Set.range (mark ∘ signatures K q k hk)))).mpr
      (fun χ => subset_span ⟨⟨b,χ⟩,rfl⟩) a
  · apply span_le.mpr
    rintro _ ⟨⟨b,χ⟩,rfl⟩
    exact (block_span_iff (q := q b) (hk b) (span qbar (Set.range (orbit K ∘ values q k)))).mp
      (fun a => subset_span ⟨⟨b,a⟩,rfl⟩) χ

theorem rank_upper_bound (hk : ∀ b i, 2 ≤ k b i) :
    finrank K (span K (Set.range (values q k))) ≤
      Nat.card (Set.range (signatures K q k hk)) := by
  classical
  rw [orbit_finrank K,total_span K q k hk]
  exact mark_bound _

theorem theorem1 (hd : DirichletOver F1) (hτ : tatePeriod ∈ F1)
    (hk : ∀ b i, 2 ≤ k b i) :
    finrank K (span K (Set.range (values q k))) =
      Nat.card (Set.range (signatures K q k hk)) := by
  classical
  rw [orbit_finrank K,total_span K q k hk]
  exact mark_finrank (independent_periods hd hτ) _

end Lists

section Single
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

omit [NumberField K] in
theorem single_span (hk : ∀ i, 2 ≤ k i) :
    span qbar (Set.range (orbit K ∘ blockValue (q := q) k)) =
    span qbar (Set.range (mark ∘ sig K (q := q) hk)) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact (block_span_iff (q := q) hk (span qbar (Set.range (mark ∘ sig K (q := q) hk)))).mpr (fun χ => subset_span ⟨χ,rfl⟩) a
  · apply span_le.mpr
    rintro _ ⟨χ,rfl⟩
    exact (block_span_iff (q := q) hk (span qbar (Set.range (orbit K ∘ blockValue (q := q) k)))).mp (fun a => subset_span ⟨a,rfl⟩) χ

theorem grid_card : Fintype.card (Dual q) = Fintype.card (Grid q) := by
  simp only [Dual,Grid,Fintype.card_pi,ZMod.card_units_eq_totient]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [←Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity .. 

theorem sig_necessary (hk : ∀ i, 2 ≤ k i) (hi : LinearIndependent K (blockValue (q := q) k)) :
    Function.Injective (sig K (q := q) hk) := by
  classical
  have h := finrank_span_eq_card hi
  rw [orbit_finrank K,single_span hk,←grid_card] at h
  have hn := mark_bound (sig K (q := q) hk)
  rw [h,Nat.card_eq_fintype_card] at hn
  have he := (Fintype.bijective_iff_surjective_and_card
    (Set.rangeFactorization (sig K (q := q) hk))).mpr
    ⟨Set.rangeFactorization_surjective,le_antisymm hn (Fintype.card_range_le _)⟩
  exact fun _ _ h => he.injective (Subtype.ext h)

theorem sig_sufficient (ha : AlgebraicIndependent qbar periods)
    (hk : ∀ i, 2 ≤ k i) (hi : Function.Injective (sig K (q := q) hk)) :
    LinearIndependent K (blockValue (q := q) k) := by
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,orbit_finrank K,single_span hk,
    finrank_span_eq_card ((mark_independent ha).comp _ hi),grid_card]

end Single
end HurwitzRank
