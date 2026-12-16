import HurwitzRank.Shift
import HurwitzRank.Galois

/-! Joint linear independence over any number field satisfying the cyclotomic
irreducibility condition.  No new transcendence axioms are used here. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open ZMod Polynomial Finset
namespace HurwitzRank

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q k : ι → ℕ} [∀ i, NeZero (q i)]

theorem alg_coeff (d : K) : algebraMap K ℂ d ∈ qbar := by
  exact IsIntegral.map (IsScalarTower.toAlgHom ℚ K ℂ) (Algebra.IsIntegral.isIntegral d)

theorem transform (ha : AlgebraicIndependent qbar periods)
    (hq : Pairwise (fun i j => (q i).Coprime (q j)))
    (hK : Irreducible (cyclotomic (∏ i, q i) K)) (hk : ∀ i, 2 ≤ k i)
    (d : K) (c : Grid q → K)
    (hc : algebraMap K ℂ d + ∑ a, algebraMap K ℂ (c a) * Xprod k a = 0)
    (b : Grid q) (t : ℂ) :
    algebraMap K ℂ d +
      ∑ a, algebraMap K ℂ (c a) * (∏ i, t^(k i) * X (k i) (b i * a i)) = 0 := by
  have : NeZero (∏ i, q i) := ⟨prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
  obtain ⟨u,hu⟩ := choices hq b
  obtain ⟨σ,hσ⟩ := realize hK u
  let m : Move := ⟨σ.toRingEquiv,u.val.val,t⟩
  have coeff (z : K) : m.Rel (algebraMap K ℂ z) (algebraMap K ℂ z) := by
    have he : m.σ (algebraMap K ℂ z) = algebraMap K ℂ z := σ.commutes z
    simpa only [he] using Move.Rel.alg m (alg_coeff z)
  apply Move.Rel.zero_eq (m := m) _ ha
  rw [← hc]
  apply (coeff d).add
  refine Move.Rel.sum _ _ _ fun a _ => (coeff (c a)).mul ?_
  unfold Xprod
  refine Move.Rel.prod _ _ _ fun i _ => ?_
  have hd : q i ∣ ∏ j, q j := dvd_prod_of_mem q (mem_univ i)
  exact m.rel_X (hk i) _ _ (hu i) (roots_action hd m.σ m.u hσ)

theorem independent_grid (ha : AlgebraicIndependent qbar periods)
    (hq : Pairwise (fun i j => (q i).Coprime (q j)))
    (hK : Irreducible (cyclotomic (∏ i, q i) K)) (hk : ∀ i, 2 ≤ k i) :
    LinearIndependent K (Xprod (q := q) k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  simp only [Algebra.smul_def] at hc
  have hz : algebraMap K ℂ 0 + ∑ a, algebraMap K ℂ (c a) * Xprod k a = 0 := by
    rw [map_zero,zero_add,hc]
  have shift (b : Grid q) : ∑ a, algebraMap K ℂ (c a) * Xprod k (b*a) = 0 := by
    simpa only [map_zero,zero_add,one_pow,one_mul,Xprod,Pi.mul_apply] using
      transform ha hq hK hk 0 c hz b 1
  exact (map_eq_zero_iff _ (algebraMap K ℂ).injective).mp
    (translated_injective hk (fun a => algebraMap K ℂ (c a)) shift a)

theorem strong_grid [Nonempty ι] (ha : AlgebraicIndependent qbar periods)
    (hq : Pairwise (fun i j => (q i).Coprime (q j)))
    (hK : Irreducible (cyclotomic (∏ i, q i) K)) (hk : ∀ i, 2 ≤ k i) :
    LinearIndependent K (fun a : Option (Grid q) => a.elim 1 (Xprod k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_option] at hc
  simp only [Algebra.smul_def,Option.elim_none,Option.elim_some,mul_one] at hc
  have hz := transform ha hq hK hk (c none) (fun a => c (some a)) hc 1 0
  have h0 (i : ι) : (0:ℂ)^k i = 0 := zero_pow (by have := hk i; omega)
  have h0p : (∏ _i : ι, (0:ℂ)) = 0 :=
    prod_eq_zero (mem_univ (Classical.arbitrary ι)) rfl
  simp only [h0,zero_mul,h0p,mul_zero,
    sum_const_zero,add_zero] at hz
  rw [hz,zero_add] at hc
  rintro (_ | a)
  · exact (map_eq_zero_iff _ (algebraMap K ℂ).injective).mp hz
  · refine Fintype.linearIndependent_iff.mp (independent_grid ha hq hK hk)
      (fun a => c (some a)) ?_ a
    simpa only [Algebra.smul_def] using hc

theorem strong_single (ha : AlgebraicIndependent qbar periods)
    {p n : ℕ} [NeZero p] (hn : 2 ≤ n) :
    LinearIndependent ℚ (fun a : Option (U p) => a.elim 1 (X n)) := by
  let r : Unit → ℕ := fun _ => p
  let w : Unit → ℕ := fun _ => n
  have hq : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => False.elim (h (Subsingleton.elim i j))
  have hK : Irreducible (cyclotomic (∏ i, r i) ℚ) :=
    cyclotomic.irreducible_rat (prod_pos fun _ _ => NeZero.pos p)
  let f : U p → Grid r := fun a _ => a
  have hf : Function.Injective f := fun _ _ h => congrFun h ()
  have hf' : Function.Injective (Option.map f) := by
    rintro (_ | a) (_ | b) <;> simp [hf.eq_iff]
  have h := (strong_grid ha hq hK (k := w) (fun _ => hn)).comp (Option.map f) hf'
  convert h using 1
  funext a
  cases a <;> simp [Xprod,f,w]

end HurwitzRank
