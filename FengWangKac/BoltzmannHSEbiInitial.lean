import FengWangKac.BoltzmannHSEbhStep

/-! # Starting the local recurrence from bounded data on a larger ball -/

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

def LocalBound (f : Velocity → ℝ) (X C : ℝ) : Prop :=
  ∀ᵐ v ∂volume, ‖v‖ ≤ X → f v ≤ C

theorem LocalBound.ball (hb : LocalBound f X C) (hf : Density f)
    (hx : ‖x‖ + r ≤ X) (hr : 0 < r) :
    (∫ v in closedBall x r, f v) ≤ (π*4/3)*r^3*C := by
  rw [← volume_velocity_ball x hr.le,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae hf.integrable.integrableOn
    (integrableOn_const measure_closedBall_lt_top.ne) ?_
  filter_upwards [ae_restrict_of_ae hb,ae_restrict_mem measurableSet_closedBall] with v hv he
  rw [mem_closedBall,dist_eq_norm] at he
  exact hv (by linarith [norm_sub_norm_le v x])

theorem LocalBound.initial (hb : LocalBound f (X+2) C) (hf : Density f) (hX : 1 ≤ X)
    (hC : 0 ≤ C) (h : Powers ν₀ α δ) (hr : 0 < r) (hu : r ≤ 1) :
    watch X δ r f ≤ 4 * (π*4/3) * C * r^α := by
  obtain ⟨x,hx⟩ := exists_top hf (smooth_probe hr) (rim_high hr hX δ)
  have hh := hb.ball hf (by linarith [hx.inside,rim_upper hr hu h.slack X] :
    ‖x‖ + r ≤ X+2) hr
  have hp : 0 ≤ sample (smooth r) f x :=
    integral_nonneg fun v => mul_nonneg (smooth_mem _ _).1 (hf.nonneg _)
  rw [watch,hx.height_eq,tapered]
  refine (mul_le_of_le_one_left hp (gate_le _ _)).trans ?_
  refine (smooth_above hf hr x).trans ((mul_le_mul_of_nonneg_left
    ((cone_under hf hr x).trans hh) (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  have he := Real.rpow_le_rpow_of_exponent_ge hr hu h.upper.le
  rw [show r^(3:ℝ) = r^3 by norm_num] at he
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (by positivity))

theorem start_watch (hb : LocalBound f (X+2) C) (hf : Density f) (hX : 1 ≤ X)
    (hC : 0 ≤ C) (h : Powers ν₀ α δ) (B : ℝ) :
    ∃ M ≥ B, 4 ≤ M ∧ ∀ r > (0:ℝ), watch X δ r f ≤ M*r^α/4 := by
  let M := max B (max 4 (16 * (π*4/3) * C))
  have h₁ : 4 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 16*(π*4/3)*C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,le_max_left _ _,h₁,fun r hr => ?_⟩
  rcases le_total r 1 with hu|hu
  · exact (hb.initial hf hX hC h hr hu).trans (by
      linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ r^α)])
  refine (height_unit hf (smooth_probe hr) (rim_high hr hX δ)).trans ?_
  have he := Real.one_le_rpow hu h.good.1.le
  linarith [le_mul_of_one_le_right (show 0 ≤ M by linarith) he]

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
