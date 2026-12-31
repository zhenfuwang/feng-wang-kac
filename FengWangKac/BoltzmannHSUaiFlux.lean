import FengWangKac.BoltzmannHSUaiPower
import FengWangKac.BoltzmannHSUafVelocity

/-! # Uniform spatial integrability of the absolute Boltzmann collision flux -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

open Appendix.Regularized

def absolute (W : Rate) (f : Velocity → ℝ) :=
  nested W (fun x => |difference f x|)

theorem absolute_nonneg (W : Rate) (f : Velocity → ℝ) (v : Velocity) :
    0 ≤ absolute W f v := integral_nonneg fun _ => integral_nonneg fun _ =>
  mul_nonneg (W.nonneg _) (abs_nonneg _)

theorem absolute_meas (W : Rate) (hf : Measurable f) : Measurable (absolute W f) :=
  (((W.measurable.mul (difference_meas hf).abs).stronglyMeasurable.integral_prod_right'
    (ν := surface)).integral_prod_right' (ν := volume)).measurable

theorem flux_le (hi : Integrable (difference f) (full b γ).law) :
    ∀ᵐ v ∂volume, |flux b γ f v| ≤ absolute (full b γ) f v := by
  have hu := (law_criterion _ _).mp hi.abs
  filter_upwards [hu.prod_right_ae] with v hv
  rw [flux,absolute,nested,nested,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hv.integral_prod_left (ae_of_all _ fun w => ?_)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((full b γ).nonneg _)]

theorem Tested.absolute_tests (h : Tested W f α K) : CubicTests (absolute W f) α K := by
  intro g hg
  have hh := h g hg
  let T (v : Velocity) := g v ^ (2-α)
  let F (x : Event) := |difference f x|
  have hu : Expected W.law (fun x => T (before x).1 * F x) K := by
    simpa only [T,F,mul_comm (g _ ^ (2-α))] using hh
  have hi := nested_int hu.integrable
  have he := (integral_nested hu.integrable).trans_le hu.le
  simp only [funext (nested_test _ _ _)] at hi he
  exact ⟨hi.congr (ae_of_all _ fun _ => mul_comm _ _),
    (integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)).trans_le he⟩

theorem Tested.positive (h : Tested W f α K) : 0 ≤ K := by
  have h₀ : Admissible (fun _ => 0) :=
    ⟨measurable_const,fun _ => le_rfl,by simp; exact ⟨integrable_zero _ _ _,by simp⟩⟩
  exact (integral_nonneg (μ := W.law) (fun _ => mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg le_rfl _))).trans (h _ h₀).le

theorem Tested.absolute_power (h : Tested W f α K) (hα : α ∈ Ioo (0:ℝ) 1)
    (hf : Measurable f) :
    Expected volume (fun v => absolute W f v ^ powerIndex α) (K ^ powerIndex α) :=
  power_from_tests (absolute_meas _ hf) (absolute_nonneg _ _) hα h.positive h.absolute_tests

theorem Tested.flux_power (h : Tested (full b γ) f α K) (hα : α ∈ Ioo (0:ℝ) 1)
    (hf : Measurable f) (hi : Integrable (difference f) (full b γ).law) :
    Expected volume (fun v => |flux b γ f v| ^ powerIndex α) (K ^ powerIndex α) := by
  refine (h.absolute_power hα hf).mono_ae ((TimeScore.flux_meas b γ hf).abs.pow_const _)
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [flux_le hi] with v hv
  exact Real.rpow_le_rpow (abs_nonneg _) hv (powerIndex_pos hα.1).le

theorem limit_power (H : S.Limit φ u) (ht : 0 ≤ t)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hα : α ∈ Ioo (max ν₀ (-2-γ)) 1) :
    Expected volume (fun v => |flux b γ (u t) v| ^ powerIndex α)
      (price b γ α (cubicCap f) (information f) ^ powerIndex α) := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hα.1
  have ha : α ∈ Ioo (0:ℝ) 1 := ⟨hb.exponent.1.trans h₁,hα.2⟩
  exact (tested_limit H ht ha h₂ (hb.moment h₁)).flux_power ha
    (H.density t ht).measurable (H.difference_integrable ht)

def upperPower (γ ν₀ : ℝ) := powerIndex (max ν₀ (-2-γ))

theorem parameters (hb : PowerAngles b β ν₀ (π/2) l D)
    (hp : 3/2 < p) (hu : p < upperPower γ ν₀) :
    ∃ α ∈ Ioo (max ν₀ (-2-γ)) 1, powerIndex α = p := by
  let m := max ν₀ (-2-γ)
  have hm : 0 < m := lt_of_lt_of_le hb.exponent.1 (le_max_left _ _)
  have hp' : 0 < p := by linarith
  have ht : p*(1+m) < 3 := (lt_div_iff₀ (by positivity : 0 < 1 + m)).mp hu
  refine ⟨3/p-1,⟨?_,?_⟩,?_⟩
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hp']
    change (m+1)*p < 3
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hp']
    linarith
  · unfold powerIndex
    rw [show 1+(3/p-1) = 3/p by ring]
    field_simp

theorem upperPower_eq (hc : γ + ν₀ ≤ -2) : upperPower γ ν₀ = 3/(-1-γ) := by
  rw [upperPower,powerIndex,max_eq_right (by linarith),show 1+(-2-γ) = -1-γ by ring]

theorem limit_exponent (H : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hp : 3/2 < p) (hu : p < upperPower γ ν₀) :
    ∃ K > (0:ℝ), ∀ t, 0 ≤ t → Expected volume (fun v => |flux b γ (u t) v| ^ p) K := by
  obtain ⟨α,hα,rfl⟩ := parameters hb hp hu
  exact ⟨1+|price b γ α (cubicCap f) (information f) ^ powerIndex α|,by positivity,
    fun t ht => (limit_power H ht hb hα).trans
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
