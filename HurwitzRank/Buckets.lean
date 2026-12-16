import HurwitzRank.RowLifts

/-! A character trivial on the allowable sign changes is odd only at odd
weights, with an even number of such occurrences at each fixed weight. -/
noncomputable section
open ZMod Finset
open scoped Classical
namespace HurwitzRank

variable {ι : Type} [Fintype ι] {q k : ι → ℕ}
variable {K : Type} [Field K] [Algebra K ℂ]

def bad (χ : Dual q) : Finset ι := univ.filter fun i => χ i (-1) ≠ 1

def bucket (χ : Dual q) (k : ι → ℕ) (w : ℕ) : Finset ι :=
  (bad χ).filter fun i => k i = w

theorem bad_odd {χ : Dual q} {i : ι} (hi : i ∈ bad χ) : χ i (-1) = -1 :=
  (χ i).even_or_odd.resolve_left (mem_filter.mp hi).2

theorem eval_bucket (χ : Dual q) (k : ι → ℕ) (w : ℕ) :
    pairing χ (flipWeight q k w) = (-1 : ℂ) ^ (bucket χ k w).card := by
  rw [←prod_const]
  unfold pairing bucket bad
  rw [prod_filter,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  simp only [flipWeight,apply_ite Units.val,Units.val_neg,Units.val_one]
  by_cases he : χ i (-1) = 1
  · split <;> simp [he]
  · have ho : χ i (-1) = -1 := (χ i).even_or_odd.resolve_left he
    rw [ite_eq_left he]
    split <;> simp [ho]

variable [DecidableEq ι] [∀ i, NeZero (q i)] {χ : Dual q}

theorem bad_weight (h : ∀ g ∈ signGroup K q k, pairing χ g = 1)
    {i : ι} (hi : i ∈ bad χ) : Odd (k i) := by
  apply (Nat.even_or_odd (k i)).resolve_left
  intro he
  have hs := h (Pi.mulSingle i (-1)) (Subgroup.subset_closure
    (show Pi.mulSingle i (-1) ∈ generators K q k from Or.inr (Or.inl ⟨i,he,rfl⟩)))
  rw [pairing_single,Units.val_neg,Units.val_one] at hs
  exact (mem_filter.mp hi).2 hs

theorem even_bucket (h : ∀ g ∈ signGroup K q k, pairing χ g = 1) (w : ℕ) :
    Even (bucket χ k w).card := by
  by_cases ht : (bucket χ k w).Nonempty
  · obtain ⟨i,hi⟩ := ht
    obtain ⟨hbad,rfl⟩ := mem_filter.mp hi
    have hs := h (flipWeight q k (k i)) (Subgroup.subset_closure
      (show flipWeight q k (k i) ∈ generators K q k from
        Or.inr (Or.inr ⟨k i,bad_weight h hbad,rfl⟩)))
    rw [eval_bucket] at hs
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ) ≠ 1)).mp hs
  · simp [not_nonempty_iff_eq_empty.mp ht]

omit [∀ i, NeZero (q i)] [Fintype ι] in
theorem choose_half {s : Finset ι} (hs : Even s.card) :
    ∃ a : Finset ι, a ⊆ s ∧ a.card = (s \ a).card := by
  obtain ⟨a,ha,he⟩ := exists_subset_card_eq (Nat.div_le_self s.card 2)
  refine ⟨a,ha,?_⟩
  rw [card_sdiff_of_subset ha,he]
  obtain ⟨m,hm⟩ := hs
  omega

omit [∀ i, NeZero (q i)] [Fintype ι] in
theorem balanced_sum {s a : Finset ι} (ha : a ⊆ s) (hc : a.card = (s \ a).card)
    (f g : ι → Degree) (x y : Degree)
    (h : ∀ i ∈ s, f i = (if i ∈ a then x else y) ∧ g i = (if i ∈ a then y else x)) :
    ∑ i ∈ s, f i = ∑ i ∈ s, g i := by
  have hx : ∑ i ∈ a, f i = ∑ i ∈ s \ a, g i := by
    rw [sum_congr (g := fun _ => x) rfl (fun i hi => (h i (ha hi)).1.trans (ite_eq_left hi)),
      sum_congr (g := fun _ => x) (s₁ := s \ a) rfl (fun i hi =>
        (h i (mem_sdiff.mp hi).1).2.trans (ite_eq_right (mem_sdiff.mp hi).2)),sum_const,sum_const,hc]
  have hy : ∑ i ∈ a, g i = ∑ i ∈ s \ a, f i := by
    rw [sum_congr (g := fun _ => y) rfl (fun i hi => (h i (ha hi)).2.trans (ite_eq_left hi)),
      sum_congr (g := fun _ => y) (s₁ := s \ a) rfl (fun i hi =>
        (h i (mem_sdiff.mp hi).1).1.trans (ite_eq_right (mem_sdiff.mp hi).2)),sum_const,sum_const,hc]
  rw [←sum_sdiff ha,←sum_sdiff (f := g) ha,hx,hy,add_comm]

end HurwitzRank
