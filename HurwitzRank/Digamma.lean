import HurwitzRank.DigammaSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Justify termwise differentiation to all *positive* orders. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HurwitzRank

def zterm (k n : ℕ) (x : ℝ) : ℝ := (((n:ℝ) + x)^k)⁻¹
def Z (k : ℕ) (x : ℝ) : ℝ := ∑' n : ℕ, zterm k n x

variable {k m : ℕ} {x : ℝ}

theorem zterm_sum (hk : 2 ≤ k) (hx : 0 < x) :
    Summable (fun n : ℕ => zterm k n x) := by
  have h := (Real.summable_one_div_nat_add_rpow x k).mpr
    (by exact_mod_cast (show 1 < k from hk))
  refine h.congr fun n => ?_
  rw [abs_of_pos (by positivity), Real.rpow_natCast,one_div,zterm]

theorem zterm_le (k n : ℕ) (hx : 0 < x) {y : ℝ} (hy : x ≤ y) :
    ‖zterm k n y‖ ≤ zterm k n x := by
  have h := hx.trans_le hy
  rw [zterm,zterm,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) k)

theorem delta_deriv (n : ℕ) (hx : 0 < x) :
    HasDerivAt (delta n) (zterm 2 n x) x := by
  have h := (((hasDerivAt_id' x).const_add (n:ℝ)).inv
    (by positivity)).const_sub ((n:ℝ)+1)⁻¹
  simp only [neg_div,neg_neg,one_div,Pi.inv_apply] at h
  exact h

theorem psiSeries_deriv (hx : x ∈ Ioo 0 2) :
    HasDerivAt psiSeries (Z 2 x) x := by
  obtain ⟨hl,hr⟩ := hx
  have hh : 0 < x/2 := by positivity
  have h := hasDerivAt_tsum_of_isPreconnected (g := delta) (g' := zterm 2)
    (zterm_sum (by decide : 2 ≤ 2) hh) (isOpen_Ioo (a := x/2) (b := 2))
    isPreconnected_Ioo
    (fun n _ hy => delta_deriv n (hh.trans hy.1))
    (fun n _ hy => zterm_le _ n hh hy.1.le)
    (show (1:ℝ) ∈ Ioo (x/2) 2 from ⟨by linarith,by norm_num⟩)
    (by simp [delta]) (show x ∈ Ioo (x/2) 2 from ⟨by linarith,hr⟩)
  exact h.const_add (-Real.eulerMascheroniConstant)

theorem zterm_deriv (hk : 2 ≤ k) (n : ℕ) (hx : 0 < x) :
    HasDerivAt (zterm k n) (-(k:ℝ) * zterm (k+1) n x) x := by
  have h := (((hasDerivAt_id' x).const_add (n:ℝ)).pow k).inv
    (by simp only [Pi.pow_apply]; positivity)
  convert! h using 1
  simp only [zterm,Pi.pow_apply,mul_one]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one,pow_succ _ (r+1),pow_succ _ r]
  field_simp

theorem Z_deriv (hk : 2 ≤ k) (hx : x ∈ Ioo 0 2) :
    HasDerivAt (Z k) (-(k:ℝ) * Z (k+1) x) x := by
  obtain ⟨hl,hr⟩ := hx
  have hh : 0 < x/2 := by positivity
  have hy : x ∈ Ioo (x/2) 2 := ⟨by linarith,hr⟩
  have h := hasDerivAt_tsum_of_isPreconnected (g := zterm k)
    (g' := fun n y => -(k:ℝ) * zterm (k+1) n y)
    ((zterm_sum (by omega : 2 ≤ k+1) hh).mul_left (k:ℝ))
    (isOpen_Ioo (a := x/2) (b := 2)) isPreconnected_Ioo
    (fun n _ hy => zterm_deriv hk n (hh.trans hy.1))
    (by
      intro n y hy'
      rw [norm_mul,norm_neg,Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left (zterm_le _ n hh hy'.1.le) (by positivity))
    hy (zterm_sum hk hl) hy
  rw [tsum_mul_left] at h
  exact h

def gammaCoeff (m : ℕ) : ℝ := (-1:ℝ)^(m+1) * m.factorial

theorem gammaCoeff_ne (m : ℕ) : gammaCoeff m ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem polygamma (hm : 0 < m) (hx : x ∈ Ioo 0 2) :
    iteratedDeriv m psi x = gammaCoeff m * Z (m+1) x := by
  induction m, hm using Nat.le_induction generalizing x with
  | base =>
    have he : psi =ᶠ[𝓝 x] psiSeries := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using psi_eq hy
    rw [iteratedDeriv_one, he.deriv_eq, (psiSeries_deriv hx).deriv]
    norm_num [gammaCoeff]
  | succ m hm ih =>
    have he : iteratedDeriv m psi =ᶠ[𝓝 x] (fun y => gammaCoeff m * Z (m+1) y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using ih hy
    rw [iteratedDeriv_succ,he.deriv_eq,
      ((Z_deriv (by omega : 2 ≤ m+1) hx).const_mul (gammaCoeff m)).deriv]
    simp only [gammaCoeff,Nat.factorial_succ,pow_succ _ (m+1)]
    push_cast
    ring

end HurwitzRank
