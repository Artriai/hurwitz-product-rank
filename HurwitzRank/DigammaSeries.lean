import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On 0 < x < 2 we derive the digamma series by differentiating Euler's
limit for log Γ.  In particular our ψ is a derivative, not a name for a
Hurwitz series. -/
noncomputable section
open Real Real.BohrMollerup Filter
open Finset (range)
open Set (Ioo)
open scoped Topology
namespace HurwitzRank

def psi : ℝ → ℝ := deriv (fun x : ℝ => log (Gamma x))

def delta (n : ℕ) (x : ℝ) : ℝ := ((n:ℝ)+1)⁻¹ - ((n:ℝ)+x)⁻¹

theorem delta_bound {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Ioo 0 2) :
    ‖delta n x‖ ≤ 1 / (n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hl,hr⟩ := hx
  have he : delta n x = (x-1)/(((n:ℝ)+1)*(n+x)) := by
    unfold delta
    field_simp
    ring
  rw [he,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)*(n+x))]
  refine div_le_div₀ (by norm_num) (by rw [abs_le]; constructor <;> linarith)
    (by positivity) ?_
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) hn'.le (by positivity)

def dEuler (n : ℕ) (x : ℝ) : ℝ :=
  (log n - (harmonic (n+1) : ℝ)) + ∑ m ∈ range (n+1), delta m x

theorem dEuler_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => logGammaSeq y n) (dEuler n x) x := by
  have hl : HasDerivAt (fun y : ℝ => y * log n + log (n.factorial:ℝ)) (log n) x := by
    simpa only [one_mul] using (((hasDerivAt_id' x).mul_const (log (n:ℝ))).add_const
      (log (n.factorial:ℝ)))
  have hs : HasDerivAt (fun y : ℝ => ∑ m ∈ range (n+1), log (y+m))
      (∑ m ∈ range (n+1), ((m:ℝ)+x)⁻¹) x := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    simpa only [one_div,add_comm x (m:ℝ)] using
      (((hasDerivAt_id' x).add_const (m:ℝ)).log (by positivity))
  have he : dEuler n x = log n - ∑ m ∈ range (n+1), ((m:ℝ)+x)⁻¹ := by
    simp only [dEuler,delta,harmonic,Finset.sum_sub_distrib]
    push_cast
    ring
  rw [he]
  exact hl.sub hs

def psiSeries (x : ℝ) : ℝ := -eulerMascheroniConstant + ∑' n : ℕ, delta n x

theorem dEuler_limit : TendstoUniformlyOn dEuler psiSeries atTop (Ioo 0 2) := by
  have hh : Tendsto (fun n : ℕ => log n - (harmonic (n+1):ℝ)) atTop
      (𝓝 (-eulerMascheroniConstant)) := by
    have h := Real.tendsto_harmonic_sub_log.neg.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with n
    rw [harmonic_succ]
    push_cast
    rw [one_div]
    ring
  have hd : TendstoUniformlyOn (fun n x => ∑ m ∈ range (n+1), delta m x)
      (fun x => ∑' n, delta n x) atTop (Ioo 0 2) := by
    have hp := tendstoUniformlyOn_tsum_nat_eventually (f := delta) (s := Ioo 0 2)
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
      (by filter_upwards [eventually_gt_atTop 0] with n hn x hx using delta_bound hn hx)
    exact fun v hv => (tendsto_add_atTop_nat 1).eventually (hp v hv)
  exact (hh.tendstoUniformlyOn_const _).add hd

theorem psi_eq {x : ℝ} (hx : x ∈ Ioo 0 2) : psi x = psiSeries x := by
  have h := hasDerivAt_of_tendstoUniformlyOn (f := fun n y => logGammaSeq y n)
    (g := fun y => log (Gamma y)) isOpen_Ioo dEuler_limit
    (Eventually.of_forall fun n _ hy => dEuler_deriv n hy.1)
    (fun _ hy => tendsto_log_gamma hy.1) hx
  exact h.deriv

end HurwitzRank
