import HurwitzRank.SignGroup

/-! Invariance of the label at larger levels, including the conductor-one
character and accidental coincidences of equal weights. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open ZMod Finset
namespace HurwitzRank

theorem index_ext {i j : DLIndex} (hn : i.n = j.n) (hN : i.N = j.N)
    (hχ : ∀ z : ℤ, i.χ z = j.χ z) : i = j := by
  rcases i with ⟨n,N,χ,hn₁,hN₁,hp₁,he₁⟩
  rcases j with ⟨m,M,ψ,hm,hM,hp₂,he₂⟩
  change n = m at hn
  change N = M at hN
  subst m M
  have : NeZero N := ⟨hN₁.ne'⟩
  have hc : χ = ψ := by
    rw [MulChar.ext_iff]
    intro a
    rw [← natCast_zmod_val a.val,←Int.cast_natCast]
    exact hχ _
  subst ψ
  rfl

variable {p d n : ℕ} [NeZero p] [NeZero d]

theorem rowD_lift (hn : 2 ≤ n) (hd : d ∣ p) (χ : Chi d) :
    rowD hn (DirichletCharacter.changeLevel hd χ) = rowD hn χ := by
  classical
  have he : Critical n (DirichletCharacter.changeLevel hd χ) ↔ Critical n χ := by
    rw [Critical,Critical,change_level_neg]
  by_cases h : Critical n χ
  · simp only [rowD,h,he.mpr h,dite_true]
  · have hn' := mt he.mp h
    rw [rowD,rowD,dite_eq_right hn',dite_eq_right h]
    have e : primitive hn (DirichletCharacter.changeLevel hd χ) hn' = primitive hn χ h :=
      index_ext rfl (DirichletCharacter.conductor_changeLevel χ hd)
        (DirichletCharacter.primitiveCharacter_changeLevel_apply hd χ)
    rw [e]

theorem rowD_one (p : ℕ) [NeZero p] (hn : 2 ≤ n) :
    rowD hn (1 : Chi p) = rowD hn (1 : Chi 1) := by
  simpa using rowD_lift hn (one_dvd p) (1 : Chi 1)

omit [NeZero p] in
theorem one_neg (p : ℕ) : (1 : Chi p) (-1) = 1 := by
  simpa using (MulChar.one_apply_coe (R' := ℂ) (-1 : U p))

theorem exists_odd (hp : 2 < p) : ∃ χ : Chi p, χ (-1) = -1 := by
  obtain ⟨χ,hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ
    (show (-1 : ZMod p) ≠ 1 from mt ZMod.neg_one_eq_one_iff.mp (by omega))
  exact ⟨χ,χ.even_or_odd.resolve_left hχ⟩

theorem exists_crit (hp : 2 < p) (n : ℕ) : ∃ χ : Chi p, Critical n χ := by
  rcases Nat.even_or_odd n with he | ho
  · exact ⟨1,by rw [Critical,one_neg,he.neg_one_pow]⟩
  obtain ⟨χ,hχ⟩ := exists_odd hp
  exact ⟨χ,by rw [Critical,hχ,ho.neg_one_pow]⟩

theorem rowD_weight {m : ℕ} {χ : Chi p} (hn : 2 ≤ n) (hm : 2 ≤ m) (he : n = m) :
    rowD hn χ = rowD hm χ := by subst m; rfl

end HurwitzRank
