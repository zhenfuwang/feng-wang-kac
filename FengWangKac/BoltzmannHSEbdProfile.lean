import FengWangKac.BoltzmannHSEbcCharge

/-! # Quadratic profile for the spatial probe with pair cancellation -/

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


namespace Interior

def clip (a : ℝ) := max (1-a) 0

def profile (a : ℝ) := (clip (a^2))^2

theorem clip_nn (a : ℝ) : 0 ≤ clip a := le_max_right _ _

theorem clip_lip (a c : ℝ) : |clip a-clip c| ≤ |a-c| := by
  unfold clip
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_left,abs_sub_comm])

theorem clip_taylor (a c : ℝ) :
    (clip c)^2 ≤ (clip a)^2 - 2*clip a*(c-a) + (c-a)^2 := by
  unfold clip
  rcases le_total a 1 with ha|ha <;> rcases le_total c 1 with hc|hc
  · rw [max_eq_left (by linarith : 0 ≤ 1-a),max_eq_left (by linarith : 0 ≤ 1-c)]
    exact le_of_eq (by ring)
  · rw [max_eq_left (by linarith : 0 ≤ 1-a),max_eq_right (by linarith : 1-c ≤ 0)]
    nlinarith [sq_nonneg (1-c)]
  · rw [max_eq_right (by linarith : 1-a ≤ 0),max_eq_left (by linarith : 0 ≤ 1-c)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]
  rw [max_eq_right (by linarith : 1-a ≤ 0),max_eq_right (by linarith : 1-c ≤ 0)]
  simp only [mul_zero,zero_mul,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_add]
  positivity

theorem profile_mem (a : ℝ) : profile a ∈ Icc (0:ℝ) 1 := by
  have h : clip (a^2) ≤ 1 := max_le (sub_le_self _ (sq_nonneg _)) zero_le_one
  exact ⟨sq_nonneg _,pow_le_one₀ (clip_nn _) h⟩

theorem profile_zero (ha : 1 ≤ a) : profile a = 0 := by
  unfold profile clip
  rw [max_eq_right (by nlinarith : 1-a^2 ≤ 0)]
  norm_num

theorem profile_le (ha : 0 ≤ a) : profile a ≤ 4 * max 0 (1-a) := by
  rcases le_total a 1 with hu|hu
  · rw [profile,clip,max_eq_left (by nlinarith : 0 ≤ 1-a^2),
      max_eq_right (by linarith : 0 ≤ 1-a)]
    have hm : 0 ≤ 1-a^2 := by nlinarith
    nlinarith [mul_nonneg hm (sq_nonneg a)]
  rw [profile_zero hu]
  positivity

theorem profile_lower (ha : 0 ≤ a) (hu : a ≤ 1/2) : 1/2 ≤ profile a := by
  have ht : 3/4 ≤ clip (a^2) := le_max_of_le_left (by nlinarith)
  unfold profile
  nlinarith

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
