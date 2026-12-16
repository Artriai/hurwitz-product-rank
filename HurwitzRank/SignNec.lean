import HurwitzRank.Buckets

/-! Necessity of the sign-group condition. We construct two different
characters with the same signature if that group is proper. No period
independence hypothesis is needed. -/
noncomputable section
open ZMod Finset
open scoped Classical
namespace HurwitzRank
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]
variable {K : Type} [Field K] [Algebra K ℂ] {χ : Dual q}

def switched (χ c : Dual q) (k : ι → ℕ) (A : ℕ → Finset ι) : Dual q :=
  fun i => if i ∈ bad χ then if i ∈ A (k i) then 1 else (χ i)⁻¹ else c i

theorem bucket_eq (h : ∀ g ∈ signGroup K q k, pairing χ g = 1) (hk : ∀ i, 2 ≤ k i)
    (c : Dual q) (A : ℕ → Finset ι) (w : ℕ) (hw : 2 ≤ w)
    (hA : A w ⊆ bucket χ k w) (hcard : (A w).card = (bucket χ k w \ A w).card) :
    ∑ i ∈ bucket χ k w, rowD (hk i) ((χ * switched χ c k A) i) =
      ∑ i ∈ bucket χ k w, rowD (hk i) (switched χ c k A i) := by
  refine balanced_sum hA hcard _ _ (Finsupp.single (.inr ()) w) (rowD hw (1 : Chi 1)) ?_
  intro i hi
  obtain ⟨hb,he⟩ := mem_filter.mp hi
  have ho : Odd w := he ▸ bad_weight h hb
  have hcrit : Critical w (χ i) := by rw [Critical,bad_odd hb,ho.neg_one_pow]
  have hinv : Critical w (χ i)⁻¹ := by
    have hmul := congrArg (fun φ : Chi (q i) => φ (-1)) (mul_inv_cancel (χ i))
    change (χ i * (χ i)⁻¹) (-1) = (1 : Chi (q i)) (-1) at hmul
    rw [MulChar.mul_apply,bad_odd hb,one_neg,neg_one_mul] at hmul
    rw [Critical,ho.neg_one_pow]
    simpa using congrArg Neg.neg hmul
  simp only [Pi.mul_apply,switched,ite_eq_left hb,he]
  split
  · rw [mul_one,rowD_one (q i)]
    simp only [rowD,hcrit,dite_true,and_self]
  · rw [mul_inv_cancel,rowD_one (q i)]
    simp only [rowD,hinv,dite_true,and_self]

theorem same_degree (h : ∀ g ∈ signGroup K q k, pairing χ g = 1)
    (hp : ∀ i, 2 < q i) (hk : ∀ i, 2 ≤ k i) :
    ∃ ψ : Dual q, (∑ i, rowD (hk i) ((χ * ψ) i)) = ∑ i, rowD (hk i) (ψ i) := by
  choose c hc using fun i => exists_crit (hp i) (k i)
  choose A hA hcard using fun w => choose_half (even_bucket h w)
  let ψ := switched χ c k A
  refine ⟨ψ,?_⟩
  let f := fun i => rowD (hk i) ((χ * ψ) i)
  let g := fun i => rowD (hk i) (ψ i)
  change ∑ i, f i = ∑ i, g i
  rw [← sum_sdiff (f := f) (subset_univ (bad χ)),← sum_sdiff (f := g) (subset_univ (bad χ))]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hb := (mem_sdiff.mp hi).2
    have he : χ i (-1) = 1 := by simpa [bad] using hb
    have he' : Critical (k i) (χ i * c i) := by
      rw [Critical,MulChar.mul_apply,he,one_mul]
      exact hc i
    simp only [f,g,ψ,switched,Pi.mul_apply,ite_eq_right hb,rowD,he',hc i,dite_true]
  · have maps : ∀ i ∈ bad χ, k i ∈ (bad χ).image k := fun i hi => mem_image_of_mem k hi
    rw [←sum_fiberwise_of_maps_to maps f,←sum_fiberwise_of_maps_to maps g]
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact bucket_eq h hk c A (k i) (hk i) (hA _) (hcard _)

theorem sign_necessary (hp : ∀ i, 2 < q i) (hk : ∀ i, 2 ≤ k i)
    (hin : Function.Injective (sig K (q := q) hk)) : signGroup K q k = ⊤ := by
  by_contra h
  obtain ⟨χ,hχ,he⟩ := separate_subgroup _ h
  obtain ⟨ψ,hψ⟩ := same_degree he hp hk
  apply hχ
  apply (mul_eq_right (b := ψ)).mp
  apply hin
  rw [sig_eq_iff]
  refine ⟨hψ,fun σ => ?_⟩
  have hd := he (diagonal q σ) (Subgroup.subset_closure
    (show diagonal q σ ∈ generators K q k from Or.inl ⟨σ,rfl⟩))
  rw [pairing_mul,hd,one_mul]

end HurwitzRank
