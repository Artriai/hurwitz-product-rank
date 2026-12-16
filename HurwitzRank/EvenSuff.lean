import HurwitzRank.SignGroup

/-! A noncritical label of even weight has conductor greater than two.
The gcd condition then forces the slot carrying that label. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open Finset
namespace HurwitzRank

theorem conductor_gt_two {p n : ℕ} [NeZero p] (χ : Chi p)
    (he : Even n) (hc : ¬ Critical n χ) : 2 < χ.conductor := by
  by_contra! h
  have hn : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hz : (-1 : ZMod χ.conductor) = 1 := ZMod.neg_one_eq_one_iff.mpr (by omega)
  apply hc
  unfold Critical
  rw [← DirichletCharacter.changeLevel_primitiveCharacter χ,
    change_level_neg,hz,map_one,he.neg_one_pow]

variable {ι : Type} [Fintype ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

theorem label_witness (hk : ∀ i, 2 ≤ k i) {χ ψ : Dual q}
    (hd : (∑ i, rowD (hk i) (χ i)) = ∑ i, rowD (hk i) (ψ i))
    (i : ι) (hc : ¬ Critical (k i) (χ i)) :
    ∃ j, ¬Critical (k j) (ψ j) ∧ k i = k j ∧ (χ i).conductor = (ψ j).conductor := by
  classical
  let l := primitive (hk i) (χ i) hc
  have he : (∑ j, rowD (hk j) (ψ j)) (.inl l) ≠ 0 := by
    rw [←hd,Finsupp.finsetSum_apply]
    intro hz
    have hn := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i
      (mem_univ _)
    simp [rowD,hc,l] at hn
  rw [Finsupp.finsetSum_apply] at he
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  by_cases h : Critical (k j) (ψ j)
  · simp [rowD,h] at hj
  · have h' : primitive (hk j) (ψ j) h = l := by
      by_contra hn
      simp [rowD,h,hn] at hj
    exact ⟨j,h,congrArg DLIndex.n h'.symm,congrArg DLIndex.N h'.symm⟩

theorem forced_slot (hk : ∀ i, 2 ≤ k i) (hg : evenSeparated q k) {χ ψ : Dual q}
    (hd : (∑ i, rowD (hk i) (χ i)) = ∑ i, rowD (hk i) (ψ i))
    (i : ι) (he : Even (k i)) (hc : ¬Critical (k i) (χ i)) :
    ¬Critical (k i) (ψ i) := by
  obtain ⟨j,hj,hij,hc'⟩ := label_witness hk hd i hc
  by_cases h : i = j
  · subst j; exact hj
  have hdvd : (χ i).conductor ∣ Nat.gcd (q i) (q j) :=
    Nat.dvd_gcd (χ i).conductor_dvd_level (by rw [hc']; exact (ψ j).conductor_dvd_level)
  have hpos : 0 < Nat.gcd (q i) (q j) := Nat.gcd_pos_of_pos_left _ (NeZero.pos _)
  exact False.elim ((conductor_gt_two (χ i) he hc).not_ge
    ((Nat.le_of_dvd hpos hdvd).trans (hg i j h hij he)))

theorem same_even_sign (hk : ∀ i, 2 ≤ k i) (hg : evenSeparated q k) {χ ψ : Dual q}
    (hd : (∑ i, rowD (hk i) (χ i)) = ∑ i, rowD (hk i) (ψ i))
    (i : ι) (he : Even (k i)) : χ i (-1) = ψ i (-1) := by
  by_cases h : Critical (k i) (χ i)
  · have h' : Critical (k i) (ψ i) := by
      by_contra hn
      exact forced_slot hk hg hd.symm i he hn h
    exact Eq.trans h (Eq.symm h')
  exact (noncritical_parity (hk i) _ h).trans
    (noncritical_parity (hk i) _ (forced_slot hk hg hd i he h)).symm

end HurwitzRank
