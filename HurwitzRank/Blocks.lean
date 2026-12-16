import HurwitzRank.Rows
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-! Tensor product of the finite character transforms on one full block. -/
noncomputable section
open OAI.NumberTheory.Transcendence
open Finset Module Submodule
namespace HurwitzRank

variable {K : Type} [Field K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

def blockValue (k : ι → ℕ) (a : Grid q) : ℂ := ∏ i, NX (k i) (a i)

def sig (K : Type) [Field K] [Algebra K ℂ] (hk : ∀ i, 2 ≤ k i) (χ : Dual q) :
    Signature K := (∑ i, rowD (hk i) (χ i),∏ i, rowC K (k i) (χ i))

def tensorB (hk : ∀ i, 2 ≤ k i) (χ : Dual q) : qbar :=
  ⟨∏ i, rowB (hk i) (χ i),prod_mem fun i _ => rowB_alg (hk i) (χ i)⟩

theorem tensorB_ne (hk : ∀ i, 2 ≤ k i) (χ : Dual q) : tensorB hk χ ≠ 0 :=
  fun h => (prod_ne_zero_iff.mpr (fun i _ => rowB_ne (hk i) (χ i))) (congrArg Subtype.val h)

def qpair (χ : Dual q) (a : Grid q) : qbar :=
  ⟨pairing χ a,prod_mem fun i _ => character_alg (χ i) _⟩

variable [DecidableEq ι]

theorem block_DFT (hk : ∀ i, 2 ≤ k i) (χ : Dual q) :
    ∑ a : Grid q, qpair χ a • orbit K (blockValue k a) =
      tensorB hk χ • mark (sig K hk χ) := by
  funext σ
  simp only [Finset.sum_apply,Pi.smul_apply]
  change (∑ a : Grid q, pairing χ a * σ (blockValue k a)) =
    (∏ i, rowB (hk i) (χ i)) * mark (sig K hk χ) σ
  simp only [pairing,blockValue,map_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : ι) (a : U (q i)) => χ i a.val * σ (NX (k i) a))]
  simp_rw [transformed_NX (hk _), moved_L (hk _)]
  simp only [mark,sig,mon_sum,MonoidHom.finsetProd_apply,Finset.prod_mul_distrib]
  rw [show (↑(∏ i, rowC K (k i) (χ i) σ⁻¹) : ℂ) =
    ∏ i, (rowC K (k i) (χ i) σ⁻¹ : ℂ) from map_prod (algebraMap qbar ℂ) _ _]

theorem grid_inverse {V : Type} [AddCommGroup V] [Module qbar V] (x : Grid q → V)
    (a : Grid q) :
    ∃ r : qbar, r ≠ 0 ∧
      (∑ χ : Dual q, qpair χ a⁻¹ • ∑ b : Grid q, qpair χ b • x b) = r • x a := by
  let r : qbar := ∏ i, ((q i).totient:qbar)
  have hr : r ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  have ho (b : Grid q) : ∑ χ : Dual q, qpair χ a⁻¹ * qpair χ b =
      if a=b then r else 0 := by
    apply (algebraMap qbar ℂ).injective
    rw [map_sum,apply_ite (algebraMap qbar ℂ),map_zero]
    simp only [r,map_mul,map_prod,map_natCast]
    exact tensor_orthogonality a b
  refine ⟨r,hr,?_⟩
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,ho]
  simp [ite_smul]

theorem block_span_iff (hk : ∀ i, 2 ≤ k i) (W : Submodule qbar (Aut K → ℂ)) :
    (∀ a : Grid q, orbit K (blockValue k a) ∈ W) ↔
    (∀ χ : Dual q, mark (sig K hk χ) ∈ W) := by
  constructor
  · intro h χ
    apply (W.smul_mem_iff (tensorB_ne hk χ)).mp
    rw [← block_DFT]
    exact sum_mem fun a _ => W.smul_mem _ (h a)
  · intro h a
    obtain ⟨r,hr,he⟩ := grid_inverse (fun b => orbit K (blockValue k b)) a
    apply (W.smul_mem_iff hr).mp
    rw [←he]
    refine sum_mem fun χ _ => W.smul_mem _ ?_
    rw [block_DFT hk]
    exact W.smul_mem _ (h χ)

end HurwitzRank
