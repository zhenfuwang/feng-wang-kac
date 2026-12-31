import FengWangKac.BoltzmannHSEafSplit
import FengWangKac.BoltzmannHSEkProduct

/-! # Absolute pair estimates at the critical velocity exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

def fee (γ : ℝ) (p : Pair) := speed p^(γ+1)

theorem fee_nn (γ : ℝ) (p : Pair) : 0 ≤ fee γ p :=
  Real.rpow_nonneg (speed_nonneg _) _

@[fun_prop] theorem fee_meas (γ : ℝ) : Measurable (fee γ) :=
  continuous_speed.measurable.pow_const _

theorem fee_dom (hγ : γ = -2-2*ν₀) (hp : 0 < ν₀) (hν : ν₀ < 1/2) (y v : Velocity) :
    fee γ (y,v) ≤ 1 + ‖v-y‖^(-(2+ν₀)) := by
  change ‖y-v‖^(γ+1) ≤ _
  rw [norm_sub_rev]
  rcases lt_trichotomy ‖v-y‖ 1 with h|h|h
  · refine le_add_of_nonneg_of_le zero_le_one ?_
    rcases (norm_nonneg (v-y)).eq_or_lt with hx|hx
    · rw [← hx,Real.zero_rpow (by linarith : γ+1 ≠ 0)]
      exact Real.rpow_nonneg le_rfl _
    exact Real.rpow_le_rpow_of_exponent_ge hx h.le (by linarith)
  · rw [h,Real.one_rpow,Real.one_rpow]
    norm_num
  exact le_add_of_le_of_nonneg (Real.rpow_le_one_of_one_le_of_nonpos h.le (by linarith))
    (by positivity)

namespace Slice
variable (hf : Slice f ν₀ X B P)
include hf

theorem fee_expected (hγ : γ = -2-2*ν₀) (y : Velocity) :
    Expected volume (fun v => f v * fee γ (y,v)) (2*P*(1+‖y‖)^22) := by
  have hi : Expected volume f 1 := ⟨hf.basic.integrable,hf.basic.mass.le⟩
  refine ((hi.add (hf.riesz y)).trans ?_).mono
    (hf.basic.measurable.mul ((fee_meas γ).comp (measurable_const.prodMk measurable_id)))
    (fun v => mul_nonneg (hf.basic.nonneg _) (fee_nn _ _)) ?_
  · have hz := one_le_mul_of_one_le_of_one_le hf.time
      (one_le_pow₀ (show 1 ≤ 1+‖y‖ from le_add_of_nonneg_right (norm_nonneg y)) (n := 22))
    linarith
  intro v
  exact (mul_le_mul_of_nonneg_left (fee_dom hγ hf.positive hf.below y v)
    (hf.basic.nonneg v)).trans_eq (by unfold weightedMass; ring)

theorem fee_close (hγ : γ = -2-2*ν₀) (hx : ‖x‖ ≤ X+1) :
    Expected volume (fun v => f v * fee γ (x,v)) (2*B*P) := by
  have hP := hf.time
  exact (hf.fee_expected hγ x).trans
    ((mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x‖) (by linarith : 1+‖x‖ ≤ 2+X) 22).trans
        hf.factor) (show 0 ≤ 2*P by linarith)).trans_eq (by ring))

theorem fee_joint (hγ : γ = -2-2*ν₀) :
    Expected volume (fun p => product f f p * fee γ p) (2*P*B) := by
  have hm : Measurable (product f f) := (hf.basic.measurable.comp measurable_fst).mul
    (hf.basic.measurable.comp measurable_snd)
  have ht := hf.time
  refine Fisher.Temporal.joint (hm.mul (fee_meas _))
    (fun p => mul_nonneg (hf.basic.pair_nonneg p) (fee_nn _ _))
    (hf.weight.scale (show 0 ≤ 2*P by linarith)) (ae_of_all _ fun y => ?_)
  have hi := (hf.fee_expected hγ y).scale (hf.basic.nonneg y)
  simp only [product,power22]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hi

end Slice

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
