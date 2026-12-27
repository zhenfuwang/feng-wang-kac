import FengWangKac.BoltzmannEntropyTangent
import FengWangKac.BoltzmannL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Entropy differentiation along a real L² curve with fixed support -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

variable {X Y : ℝ → Space μ} {x y u v : Space μ} {t d : ℝ}

def functional (x : Space μ) := ∫ a, primitive (x a) ∂μ

theorem functional_bound (hd : 0 < d)
    (hx : Integrable (fun a => primitive (x a)) μ)
    (hy : Integrable (fun a => primitive (y a)) μ)
    (hv : ⇑v =ᵐ[μ] fun a => log (x a))
    (hc : ∀ᵐ a ∂μ, y a = 0 ∧ x a = 0 ∨ 0 ≤ y a ∧ d ≤ x a) :
    |functional y - functional x - ⟪y-x,v⟫_ℝ| ≤ d⁻¹ * ‖y-x‖^2 := by
  have hi : Integrable (fun a => (y-x) a * v a) μ :=
    (Lp.memLp (y-x)).integrable_mul (Lp.memLp v)
  rw [functional,functional,pairing,← integral_sub hy hx,← integral_sub (hy.sub' hx) hi,
    norm_square,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((Lp.memLp (y-x)).integrable_sq.const_mul _)
  filter_upwards [hv,hc,Lp.coeFn_sub y x] with a ha hb he
  rw [Real.norm_eq_abs,he,Pi.sub_apply,ha]
  exact primitive_error hd hb

private theorem derivative_remainder {R H : ℝ → ℝ}
    (hh : HasDerivAt H 0 t) (ht : H t = 0)
    (hb : ∀ᶠ s in 𝓝 t, |R s| ≤ H s) : HasDerivAt R 0 t := by
  have hr : R t = 0 := abs_nonpos_iff.mp (ht ▸ hb.self_of_nhds)
  rw [hasDerivAt_iff_isLittleO] at hh ⊢
  simp only [ht,hr,smul_zero,sub_zero] at hh ⊢
  refine (Asymptotics.IsBigO.of_bound' ?_).trans_isLittleO hh
  filter_upwards [hb] with s hs
  exact hs.trans (le_abs_self _)

theorem functional_derivative (hd : 0 < d) (hX : HasDerivAt X u t)
    (hi : ∀ᶠ s in 𝓝 t, Integrable (fun a => primitive (X s a)) μ)
    (hv : ⇑v =ᵐ[μ] fun a => log (X t a))
    (hc : ∀ᶠ s in 𝓝 t, ∀ᵐ a ∂μ,
      X s a = 0 ∧ X t a = 0 ∨ 0 ≤ X s a ∧ d ≤ X t a) :
    HasDerivAt (fun s => functional (X s)) ⟪u,v⟫_ℝ t := by
  let R (s : ℝ) := functional (X s) - functional (X t) - ⟪X s-X t,v⟫_ℝ
  have hh : HasDerivAt (fun s => d⁻¹ * ‖X s-X t‖^2) 0 t := by
    simpa only [sub_self,inner_zero_left,mul_zero] using
      (hX.sub_const (X t)).norm_sq.const_mul d⁻¹
  have hr : HasDerivAt R 0 t := by
    refine derivative_remainder hh (by simp) ?_
    filter_upwards [hi,hc] with s hs hs'
    exact functional_bound hd hi.self_of_nhds hs hv hs'
  have he := (hr.add ((hX.sub_const (X t)).inner ℝ (hasDerivAt_const t v))).add_const
    (functional (X t))
  simpa only [R,Pi.add_apply,inner_zero_right,zero_add,sub_add_cancel] using he

end FengWangKac.Boltzmann
