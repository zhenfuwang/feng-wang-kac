import FengWangKac.BoltzmannHSEbnOffer

/-! # Uniform compact control for Hölder slices -/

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


namespace Bootstrap
structure Stock (f : Velocity → ℝ) (ν₀ X B P M δ : ℝ) : Prop extends Regular f ν₀ X B P where
  scale : B ≤ M
  order : δ ∈ Ioc (0:ℝ) (1/2)
  local_data : Controlled (value f) (X+4) M δ
  variation : Relaxation.TranslationBound f M

def quota (M : ℝ) := (1+π*4/3)*M

def Raw (f : Velocity → ℝ) (X r Z : ℝ) : Prop :=
  ∀ y, ‖y‖ ≤ X+1 → (∫ v in closedBall y (2*r), f v) ≤ 8*Z

namespace Stock
variable (hs : Stock f ν₀ X B P M δ)
include hs

theorem big : 1 ≤ M := hs.one.trans hs.scale
theorem nn : 0 ≤ M := zero_le_one.trans hs.big

theorem spare : M ≤ quota M := by
  unfold quota
  exact le_mul_of_one_le_left hs.nn (le_add_of_nonneg_right (by positivity))

theorem quota_nn : 0 ≤ quota M := hs.nn.trans hs.spare

theorem local_bound : LocalBound f (X+4) M := by
  filter_upwards [value_ae hs.basic] with v hv hh
  exact hv.symm.trans_le (hs.local_data.1 _ hh).2

theorem growth (hy : ‖y‖ ≤ X+1) : BallGrowth f y 0 (quota M) 3 := by
  intro r hr _
  rw [show r^(3:ℝ) = r^3 by norm_num]
  rcases le_total r 1 with hu|hu
  · refine (hs.local_bound.ball hs.basic (by linarith) hr).trans ?_
    have hM := hs.nn
    unfold quota
    linarith only [show 0 ≤ M*r^3 by positivity]
  refine (setIntegral_le_integral hs.basic.integrable (ae_of_all _ hs.basic.nonneg)).trans ?_
  rw [hs.basic.mass]
  exact one_le_mul_of_one_le_of_one_le (hs.big.trans hs.spare) (one_le_pow₀ hu)

theorem mass (hy : ‖y‖ ≤ X+1) (hr : 0 < r) :
    (∫ v in closedBall y r, f v) ≤ quota M*r^3 := by
  simpa using hs.growth hy r hr hr.le

theorem cap (hr : 0 < r) (hu : r ≤ 1) : Cap f X r B (quota M*r^3) := by
  have h₀ := hs.quota_nn
  refine ⟨hr,by positivity,?_,?_⟩
  · intro y
    by_cases hy : ‖y‖ ≤ X
    · exact (mul_le_of_le_one_left (sample_nn hs.basic hr _) (gate_le _ _)).trans
        ((cone_under hs.basic hr _).trans (hs.mass (by linarith) hr))
    simp only [tapered,gate,loc_zero (le_of_not_ge hy),zero_pow (by norm_num : 3 ≠ 0),zero_mul]
    positivity
  simpa using reserve_power' hs.one hr hu
    (show (3:ℝ) ∈ Ioc 0 3 from ⟨by norm_num,le_rfl⟩) (hs.scale.trans hs.spare) le_rfl

theorem raw (hr : 0 < r) : Raw f X r (quota M*r^3) := by
  intro y hy
  exact (hs.mass hy (by positivity : 0 < 2*r)).trans_eq (by ring)

end Stock

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
