import HurwitzRank.EvenSuff

/-! Evaluate the degree vector at signs to treat all repeated odd weights
at once, then extend equality of characters from the generators to G. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open Finset
namespace HurwitzRank

def signVar (w : ℕ) : Label → ℂ :=
  Sum.elim (fun i => if i.n = w then -1 else 1) (fun _ => 1)

theorem sign_eval {n p : ℕ} [NeZero p] (hn : 2 ≤ n) (χ : Chi p) (w : ℕ) :
    χ (if n = w then -1 else 1) =
      (if n = w then (-1 : ℂ)^n else 1) * mon (signVar w) (rowD hn χ) := by
  classical
  by_cases h : Critical n χ
  · simp only [rowD,h,dite_true,mon_single,signVar,Sum.elim_inr,one_pow,mul_one]
    split
    · exact h
    · exact map_one _
  · have he : χ (-1) = -((-1:ℂ)^n) := by
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp _).resolve_left h
      rw [← map_pow,pow_right_comm]
      simp
    simp only [rowD,h,dite_false,mon_single,signVar,Sum.elim_inl,pow_one,primitive]
    split <;> simp [he]

variable {K : Type} [Field K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

theorem flip_eval (hk : ∀ i, 2 ≤ k i) (χ : Dual q) (w : ℕ) :
    pairing χ (flipWeight q k w) =
      (∏ i, if k i = w then (-1:ℂ)^(k i) else 1) *
      mon (signVar w) (∑ i, rowD (hk i) (χ i)) := by
  rw [mon_sum,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [←sign_eval]
  simp only [flipWeight,apply_ite Units.val,Units.val_neg,Units.val_one]

theorem degree_forces_injective [DecidableEq ι] (hk : ∀ i, 2 ≤ k i)
    (hg : evenSeparated q k) (hS : signGroup K q k = ⊤) :
    Function.Injective (sig K (q := q) hk) := by
  intro χ ψ h
  obtain ⟨hd,hc⟩ := (sig_eq_iff hk χ ψ).mp h
  have he : Set.EqOn (pairHom χ) (pairHom ψ) (generators K q k) := by
    intro g hg'
    change pairing χ g = pairing ψ g
    rcases hg' with ⟨σ,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨w,_,rfl⟩
    · exact hc σ
    · rw [pairing_single,pairing_single,Units.val_neg,Units.val_one]
      exact same_even_sign hk hg hd i hi
    · rw [flip_eval hk,flip_eval hk,hd]
  apply pairing_ext
  intro g
  apply MonoidHom.eqOn_closure he
  change g ∈ signGroup K q k
  rw [hS]
  exact Subgroup.mem_top _

end HurwitzRank
