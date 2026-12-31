import FengWangKac.BoltzmannHSEarDerivative

/-! # An integrating factor for Lipschitz functions with almost-everywhere drift -/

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

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

def attenuation (d t a : ℝ) := exp (d*(a-t))

theorem attenuation_deriv (d t a : ℝ) :
    HasDerivAt (attenuation d t) (d*attenuation d t a) a := by
  have hi := (((hasDerivAt_id' a).sub_const t).const_mul d).exp
  rw [mul_one,mul_comm (exp _)] at hi
  exact hi

theorem attenuation_le (hd : 0 ≤ d) (ha : a ≤ t) : attenuation d t a ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr ha))

theorem attenuation_gap (hd : 0 ≤ d) (ha : a ≤ t) (hτ : τ ≤ t) :
    |attenuation d t a - attenuation d t τ| ≤ d*|a-τ| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (a-τ)]
  refine (convex_Iic t).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (attenuation_deriv d t y).differentiableAt) ?_ hτ ha
  intro y hy
  have hh : 0 ≤ attenuation d t y := (exp_pos _).le
  rw [(attenuation_deriv d t y).deriv,Real.norm_of_nonneg (mul_nonneg hd hh)]
  exact mul_le_of_le_one_right hd (attenuation_le hd hy)

def weighted (V : ℝ → ℝ) (Y d t a : ℝ) := attenuation d t a * (V a-Y)

theorem weighted_lip (hv : LipschitzOnWith k₀ V₀ (Icc s t))
    (hu : ∀ y ∈ Icc s t, |V₀ y| ≤ 1) (hd : 0 ≤ d) (Y : ℝ) :
    LipschitzOnWith ⟨(1+|Y|)*d+k₀,by positivity⟩ (weighted V₀ Y d t) (Icc s t) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha τ hτ
  rw [Real.dist_eq,Real.dist_eq,weighted,weighted,
    show attenuation d t a * (V₀ a-Y) - attenuation d t τ * (V₀ τ-Y) =
      (V₀ a-Y)*(attenuation d t a-attenuation d t τ) +
      attenuation d t τ*(V₀ a-V₀ τ) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ attenuation d t τ from (exp_pos _).le)]
  have he := hv.dist_le_mul a ha τ hτ
  rw [Real.dist_eq,Real.dist_eq] at he
  have h₁ := (abs_sub _ _).trans (add_le_add (hu a ha) (le_rfl : |Y| ≤ |Y|))
  have h₂ := mul_le_mul h₁ (attenuation_gap hd ha.2 hτ.2) (abs_nonneg _) (by positivity)
  have h₃ := (mul_le_of_le_one_left (abs_nonneg _) (attenuation_le hd hτ.2)).trans he
  exact (add_le_add h₂ h₃).trans_eq (by change _ = ((1+|Y|)*d+(k₀:ℝ))*_; ring)

theorem weighted_deriv (hv : HasDerivAt V₀ M a) (Y d t : ℝ) :
    HasDerivAt (weighted V₀ Y d t)
      (attenuation d t a * (M+d*(V₀ a-Y))) a := by
  have hh := (attenuation_deriv d t a).mul (hv.sub_const Y)
  convert hh using 1
  ring

theorem lip_deriv (hv : LipschitzOnWith k₀ V₀ (Icc s t)) :
    ∀ᵐ a : ℝ ∂volume, a ∈ Ioo s t → HasDerivAt V₀ (deriv V₀ a) a := by
  filter_upwards [hv.ae_differentiableWithinAt_of_mem_real] with a ha
  intro h₀
  exact ((ha (Ioo_subset_Icc_self h₀)).differentiableAt (Icc_mem_nhds h₀.1 h₀.2)).hasDerivAt

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
