import HurwitzRank.Fourier
import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Index
import OAI.NumberTheory.Transcendence.Shared.TatePeriod
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.Ring

/-! Algebraic correspondence on the period polynomial ring.
The target can be arbitrary: only the source needs to be algebraically independent.
No choice of extension on a transcendence basis is needed at this step. -/
noncomputable section
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open ZMod DirichletCharacter HurwitzZeta

namespace HurwitzRank
abbrev Label := Sum DLIndex Unit

def periods : Label → ℂ := Sum.elim DLIndex.val (fun _ => tatePeriod)

def twist (σ : ℂ ≃+* ℂ) {q : ℕ} (χ : Chi q) : Chi q :=
  χ.ringHomComp σ.toRingHom

@[simp] theorem twist_apply (σ : ℂ ≃+* ℂ) {q : ℕ} (χ : Chi q) (a : ZMod q) :
    twist σ χ a = σ (χ a) := rfl

def goalL (σ : ℂ ≃+* ℂ) (u : ℕ) (t : ℂ) (k : ℕ) {q : ℕ} (χ : Chi q) : ℂ :=
  t^k * (σ (χ u))⁻¹ * L k (twist σ χ)

structure Move where
  σ : ℂ ≃+* ℂ
  u : ℕ
  t : ℂ

namespace Move
variable (m : Move)

def target : Label → ℂ :=
  Sum.elim (fun i => goalL m.σ m.u m.t i.n i.χ) (fun _ => m.t * tatePeriod)

def evaluate : MvPolynomial Label qbar →+* ℂ :=
  MvPolynomial.eval₂Hom (m.σ.toRingHom.comp (algebraMap qbar ℂ)) m.target

def Rel (x y : ℂ) : Prop :=
  ∃ p : MvPolynomial Label qbar, MvPolynomial.aeval periods p = x ∧ m.evaluate p = y

variable {m} {x y z w : ℂ}

theorem Rel.zero_eq (h : m.Rel 0 y) (ha : AlgebraicIndependent qbar periods) : y = 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  have h0 : p = 0 := (algebraicIndependent_iff_injective_aeval.mp ha) (hp.trans (map_zero _).symm)
  rw [h0,map_zero]

theorem Rel.add (a : m.Rel x y) (b : m.Rel z w) : m.Rel (x+z) (y+w) := by
  obtain ⟨p,rfl,rfl⟩ := a
  obtain ⟨q,rfl,rfl⟩ := b
  exact ⟨p+q, map_add .., map_add ..⟩

theorem Rel.mul (a : m.Rel x y) (b : m.Rel z w) : m.Rel (x*z) (y*w) := by
  obtain ⟨p,rfl,rfl⟩ := a
  obtain ⟨q,rfl,rfl⟩ := b
  exact ⟨p*q, map_mul .., map_mul ..⟩

theorem Rel.pow (a : m.Rel x y) (n : ℕ) : m.Rel (x^n) (y^n) := by
  obtain ⟨p,rfl,rfl⟩ := a
  exact ⟨p^n,map_pow ..,map_pow ..⟩

variable (m)

theorem Rel.alg (h : x ∈ qbar) : m.Rel x (m.σ x) := by
  refine ⟨MvPolynomial.C ⟨x,h⟩, ?_, ?_⟩
  · rw [MvPolynomial.aeval_C]; rfl
  · rw [evaluate, MvPolynomial.eval₂Hom_C]; rfl

theorem Rel.rat (r : ℚ) : m.Rel r r := by
  have h : (r : ℂ) ∈ qbar := qbar.algebraMap_mem r
  simpa only [map_ratCast] using Rel.alg m h

theorem Rel.zero : m.Rel 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem Rel.one : m.Rel 1 1 := ⟨1,map_one _,map_one _⟩

theorem Rel.period (i : Label) : m.Rel (periods i) (m.target i) := by
  refine ⟨MvPolynomial.X i, MvPolynomial.aeval_X .., ?_⟩
  rw [evaluate,MvPolynomial.eval₂Hom_X']

theorem Rel.tate : m.Rel tatePeriod (m.t * tatePeriod) := Rel.period m (.inr ())

theorem Rel.primitive (i : DLIndex) : m.Rel i.val (goalL m.σ m.u m.t i.n i.χ) :=
  Rel.period m (.inl i)

variable {m}

theorem Rel.sum {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (h : ∀ i ∈ s, m.Rel (f i) (g i)) : m.Rel (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rel.zero m
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Rel.prod {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (h : ∀ i ∈ s, m.Rel (f i) (g i)) : m.Rel (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rel.one m
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Move
end HurwitzRank
