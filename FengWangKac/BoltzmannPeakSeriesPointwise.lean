import FengWangKac.BoltzmannPeakSeriesWeights

/-! # A scale-sensitive error in the Hardy integration by parts -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

open Fisher.Clipped

theorem weighted_bound (hp : 1 < p) (hu : 2*p < 3)
    (hs : 0 ≤ s) (i : Fin 3) (n : ℕ) (v : Velocity) :
    let r := MassTime.radius n
    r^(2*p-2)*(s*|Clipped.projection i v| * Clipped.inverse p r v -
      slack p*Clipped.inverse p r v) ≤ s*bandWeight p s n := by
  intro r
  have hr : 0 < r := MassTime.radius_pos n
  have hd := slack_pos hu
  have hi := Clipped.inverse_pos hr p v
  rw [bandWeight,LogPeak.profile,← radius_inc,← radius_dec,Real.rpow_one,
    show 2*p-1-1 = 2*p-2 by ring,mul_min_of_nonneg _ _ hs]
  apply le_min
  · let d := max r ‖v‖
    have hx : 0 < d := hr.trans_le (le_max_left _ _)
    have he : d*d^(-(2*p)) = d^(1-2*p) := by
      rw [sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one]
    have ht := mul_le_mul ((projection_le i v).trans (le_max_right r _))
      (kernel_up hp hr v) hi.le hx.le
    have hh := (ht.trans_eq he).trans (Real.rpow_le_rpow_of_nonpos hr (le_max_left _ _)
      (by linarith : 1-2*p ≤ 0))
    refine (mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg hd.le hi.le)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hh hs)))
      (by positivity : 0 ≤ r^(2*p-2))).trans_eq ?_
    change r^(2*p-2)*(s*r^(1-2*p)) = s*r⁻¹
    rw [mul_left_comm,← Real.rpow_add hr,show 2*p-2+(1-2*p) = -1 by ring,Real.rpow_neg_one]
  have hh := Clipped.absorb hp hu hs (abs_nonneg (Clipped.projection i v))
    (Clipped.radius_pos hr v) (by rw [sq_abs]; exact projection_sq _ _ _)
  rw [← mul_assoc s _ ((MassTime.radius n)^(2*p-2))]
  rw [mul_comm (s*_) ((MassTime.radius n)^(2*p-2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : slack p^(1-2*p)*s^(2*p) = s*(s/slack p)^(2*p-1) := by
    rcases hs.eq_or_lt with hz|hz
    · rw [← hz,Real.zero_rpow (by linarith : 2*p ≠ 0),mul_zero,zero_mul]
    rw [Real.div_rpow hz.le hd.le,← mul_div_assoc,mul_comm s,← Real.rpow_add_one hz.ne',
      sub_add_cancel,show 1-2*p = -(2*p-1) by ring,Real.rpow_neg hd.le,inv_mul_eq_div]
  exact (sub_le_iff_le_add'.mpr hh).trans_eq he

def totalFlux (f : Velocity → ℝ) (p r : ℝ) (x v : Velocity) :=
  ∑ i : Fin 3, Clipped.flux f (probe i p r x) (basis i) v

theorem flux_integral (hf : LogSlice f c C a A L) (hp : 1 < p) (hr : 0 < r)
    (x : Velocity) :
    Expected volume (totalFlux f p r x) 0 := by
  have he := Expected.sum (u := fun i => Clipped.flux f (probe i p r x) (basis i))
    (b := fun _ => 0) Finset.univ fun i _ => by
      have hh := Clipped.flux_identity hf (probe_field hr hp i x)
        (ae_of_all _ fun v => (probe_deriv hr i p x v).differentiableAt)
        (Higher.norm_basis i).le
      exact ⟨hh.1,hh.2.le⟩
  simpa only [Finset.sum_const_zero] using he

theorem direction (hf : LogSlice f c C a A L) (hp : 1 < p) (hu : 2*p < 3)
    (x v : Velocity) (n : ℕ) (i : Fin 3) :
    let r := MassTime.radius n
    r^(2*p-2)*(f v*(fderiv ℝ (probe i p r x) v (basis i) -
      slack p*Clipped.inverse p r (v-x))) ≤ r^(2*p-2)*Clipped.flux f (probe i p r x) (basis i) v +
      f v*‖logGradient f v‖*bandWeight p ‖logGradient f v‖ n := by
  intro r
  have hr : 0 < r := MassTime.radius_pos n
  have h := (neg_le_abs (fderiv ℝ (logDensity f) v (basis i) *
    Clipped.projection i (v-x))).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (Critical.Moderate.basis_bound f v i) (abs_nonneg _)))
  have ht := mul_le_mul_of_nonneg_right h (inverse_pos hr p (v-x)).le
  have he := weighted_bound hp hu (norm_nonneg (logGradient f v)) i n (v-x)
  rw [Clipped.flux_eq hf (probe_deriv hr i p x v).differentiableAt,probe,current]
  linarith only [mul_le_mul_of_nonneg_left he (hf.density.pos v).le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
      (show 0 ≤ r^(2*p-2) by positivity)) (hf.density.pos v).le]

theorem pointwise (hf : LogSlice f c C a A L) (hp : 1 < p) (hu : 2*p < 3)
    (x v : Velocity) (n : ℕ) :
    let r := MassTime.radius n
    3*slack p*(r^(2*p-2)*Interior.cut f x (2*p) r v) ≤
      2^p*(r^(2*p-2)*totalFlux f p r x v +
        3*f v*‖logGradient f v‖*bandWeight p ‖logGradient f v‖ n) := by
  intro r
  have hr : 0 < r := MassTime.radius_pos n
  have hv := (hf.density.pos v).le
  have hd := slack_pos hu
  have hq : 0 ≤ r^(2*p-2) := by positivity
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => direction hf hp hu x v n i
  change _ ≤ _ at h₁
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Clipped.divergence_bound hr hp x v) hv) hq
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (kernel_down hp hr (v-x)) hv) hq
  unfold totalFlux Interior.cut
  unfold slack at *
  dsimp [r] at *
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3*((3-2*p)/6) by linarith),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^p),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℝ)^p)]

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
