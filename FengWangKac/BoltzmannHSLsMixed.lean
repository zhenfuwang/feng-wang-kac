import FengWangKac.BoltzmannHSLsShift

/-! # Lipschitz time regularity of the speed-weighted product -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus
variable {S : Scheme b γ f}

def pairPrice (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  fluxPrice b γ f + (1+Fisher.cubicCap f) * |dualPrice b γ f| * scale γ


theorem time_lipschitz (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    velocityL1 (u t) (u s) ≤ fluxPrice b γ f * |t-s| := by
  have he : ∀ r ∈ Ioc s t, velocityL1 (flux b γ (u r)) (fun _ => 0) ≤ fluxPrice b γ f := by
    intro r hr
    simpa only [velocityL1,sub_zero,Real.norm_eq_abs] using h.flux_l1 (hs.trans hr.1.le)
  have hh := StrongLimit.remainder h hs ht (integrable_zero _ _ _) he
  have hz : embed (fun _ => 0) = 0 := by
    apply Lp.ext
    exact (ae_embed (integrable_zero _ _ _)).trans (Lp.coeFn_zero _ _ _).symm
  rw [hz,smul_zero,sub_zero,← dist_eq_norm,dist_embed
    (h.density t (hs.trans ht)).integrable (h.density s hs).integrable] at hh
  rwa [abs_of_nonneg (sub_nonneg.mpr ht)]

theorem local_lipschitz (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t)
    (hg : Density g) (hB : Expected volume (fun v => g v^3) (Fisher.cubicCap f)) :
    Expected volume
      (fun p : Pair => localPower γ (p.1-p.2) * (gap (u t) (u s) p.1 * g p.2))
      (((1+Fisher.cubicCap f) * (dualPrice b γ f * |t-s|)) * scale γ) := by
  have hm : Measurable (gap (u t) (u s)) :=
    ((h.density t (hs.trans ht)).measurable.sub (h.density s hs).measurable).abs
  apply averaged hm (fun _ => abs_nonneg _) hg S.soft
  intro z
  have hb := (integral_nonneg fun v => pow_nonneg (hg.nonneg v) 3).trans hB.le
  have hn : 0 < 1 + Fisher.cubicCap f := by positivity
  have hh := (tested_gap h hs ht (shifted_admissible hg hB z)).scale hn.le
  simpa only [mul_left_comm (gap _ _ _),mul_inv_cancel_left₀ hn.ne'] using hh

theorem mixed_lipschitz (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t)
    (hg : Density g) (hB : Expected volume (fun v => g v^3) (Fisher.cubicCap f)) :
    Expected volume (fun p : Pair => speed p ^ γ * product (gap (u t) (u s)) g p)
      (pairPrice b γ f * |t-s|) := by
  have hd := h.density t (hs.trans ht)
  have he := h.density s hs
  have hi : Expected volume (product (gap (u t) (u s)) g) (fluxPrice b γ f * |t-s|) := by
    refine ⟨(hd.integrable.sub' he.integrable).abs.mul_prod hg.integrable,?_⟩
    unfold product
    rw [Measure.volume_eq_prod,integral_prod_mul,hg.mass,mul_one]
    exact time_lipschitz h hs ht
  have hp := hi.add (local_lipschitz h hs ht hg hB)
  refine (hp.trans (B := pairPrice b γ f * |t-s|) ?_).mono
      ((continuous_speed.measurable.pow_const _).mul (((hd.measurable.sub he.measurable).abs.comp
        measurable_fst).mul (hg.measurable.comp measurable_snd))) (fun p =>
        mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (mul_nonneg (abs_nonneg _) (hg.nonneg _)))
      (fun p => ?_)
  · have hc := (integral_nonneg fun v => pow_nonneg (hg.nonneg v) 3).trans hB.le
    have hn := scale_nonneg γ
    unfold pairPrice
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (dualPrice b γ f))
      (show 0 ≤ (1+Fisher.cubicCap f) * |t-s| * scale γ by positivity)]
  · have hh : speed p ^ γ ≤ 1 + localPower γ (p.1-p.2) := by
      rcases lt_or_ge (speed p) 1 with h₀|h₀
      · rw [localPower,Set.indicator_of_mem (show ‖p.1-p.2‖ ∈ Iio (1:ℝ) from h₀)]
        exact le_add_of_nonneg_left zero_le_one
      exact (Real.rpow_le_one_of_one_le_of_nonpos h₀ (by linarith [S.soft.2] : γ ≤ 0)).trans
        (le_add_of_nonneg_right (localPower_nonneg _ _))
    exact (mul_le_mul_of_nonneg_right hh
      (mul_nonneg (abs_nonneg _) (hg.nonneg _))).trans_eq (by rw [add_mul,one_mul];rfl)

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
