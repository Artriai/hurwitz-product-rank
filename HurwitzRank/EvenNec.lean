import HurwitzRank.RowLifts

/-! The common odd character gives a collision when the even-weight
conductor condition fails. This argument is unconditional. -/
noncomputable section
open ZMod Finset
namespace HurwitzRank

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]
variable {K : Type} [Field K] [Algebra K ℂ]

theorem sum_single_row (hk : ∀ i, 2 ≤ k i) (i : ι) (χ : Chi (q i)) :
    (∑ j, rowD (hk j) ((Pi.mulSingle i χ : Dual q) j)) + rowD (hk i) (1 : Chi (q i)) =
    (∑ j, rowD (hk j) (1 : Chi (q j))) + rowD (hk i) χ := by
  rw [← sum_erase_add _ (fun j => rowD (hk j) ((Pi.mulSingle i χ : Dual q) j)) (mem_univ i),
    ← sum_erase_add _ (fun j => rowD (hk j) (1 : Chi (q j))) (mem_univ i),
    Pi.mulSingle_eq_same,add_right_comm]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Pi.mulSingle_eq_of_ne (mem_erase.mp hj).1]

theorem even_necessary (hk : ∀ i, 2 ≤ k i)
    (hin : Function.Injective (sig K (q := q) hk)) : evenSeparated q k := by
  intro i j hij he _
  by_contra! h
  let d := Nat.gcd (q i) (q j)
  have : NeZero d := ⟨by unfold d; omega⟩
  obtain ⟨χ,hχ⟩ := exists_odd (show 2 < d from h)
  have di : d ∣ q i := Nat.gcd_dvd_left _ _
  have dj : d ∣ q j := Nat.gcd_dvd_right _ _
  let xi := DirichletCharacter.changeLevel di χ
  let xj := DirichletCharacter.changeLevel dj χ
  let a : Dual q := Pi.mulSingle i xi
  let b : Dual q := Pi.mulSingle j xj
  have hh : sig K hk a = sig K hk b := by
    rw [sig_eq_iff]
    constructor
    · have h0 : rowD (hk i) (1 : Chi (q i)) = rowD (hk j) (1 : Chi (q j)) := by
        rw [rowD_one (q i),rowD_one (q j),rowD_weight (hk i) (hk j) he]
      have h1 : rowD (hk i) xi = rowD (hk j) xj := by
        unfold xi xj
        rw [rowD_lift,rowD_lift,rowD_weight (hk i) (hk j) he]
      refine add_right_cancel (b := rowD (hk i) (1 : Chi (q i))) ?_
      unfold a b
      rw [sum_single_row,h0,sum_single_row,h1]
    · intro σ
      unfold a b
      rw [single_pairing,single_pairing]
      change xi (cyc K (q i) σ).val = xj (cyc K (q j) σ).val
      rw [←cut_apply,←cut_apply]
      unfold xi xj
      rw [cut_level,cut_level]
  have hne := congrFun (hin hh) i
  change (Pi.mulSingle i xi : Dual q) i = (Pi.mulSingle j xj : Dual q) i at hne
  rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_of_ne hij] at hne
  have hneg : xi (-1) = -1 := (change_level_neg di χ).trans hχ
  rw [hne,one_neg] at hneg
  norm_num at hneg

end HurwitzRank
