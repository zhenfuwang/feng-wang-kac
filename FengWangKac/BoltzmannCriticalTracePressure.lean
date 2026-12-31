import FengWangKac.BoltzmannCriticalTraceGlobal

/-! # Dyadic increments of the truncated critical potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato
open LocalMass.Kato.InteriorTrace
open MassTime (radius_pos radius_one twice)
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem pressure_one (hf : Density f) (hk : 0 < κ) (x : Velocity) :
    pressure f 1 κ x ≤ 1 := by
  refine (integral_mono (cut_int hf hk one_pos x) hf.integrable (fun v => ?_)).trans_eq hf.mass
  simpa using (cut_inside (x := x) (r := 1) (v := v) hf hk one_pos (le_max_left _ _))

theorem increment (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (x : Velocity) :
    pressure f r κ x ≤ pressure f (2*r) κ x +
      r^(-κ)*(∫ v in closedBall x (2*r), f v) := by
  have hi := cut_int hf hk (by positivity : 0 < 2*r) x
  have hi' := (hf.integrable.indicator (measurableSet_closedBall
    (x := x) (ε := 2*r))).const_mul (r^(-κ))
  rw [pressure,pressure,← integral_indicator measurableSet_closedBall,
    ← integral_const_mul,← integral_add hi hi']
  refine integral_mono (cut_int hf hk hr x) (hi.add hi') (fun v => ?_)
  dsimp only
  by_cases hv : v ∈ closedBall x (2*r)
  · rw [indicator_of_mem hv]
    exact le_add_of_nonneg_of_le (cut_nn hf _ _ _ _) (cut_inside hf hk hr (le_max_left _ _))
  have hh : 2*r ≤ ‖v-x‖ := by
    rw [mem_closedBall,dist_eq_norm] at hv
    exact (lt_of_not_ge hv).le
  rw [indicator_of_notMem hv,mul_zero,add_zero,Interior.cut,Interior.cut,max_eq_right hh,
    max_eq_right (by linarith : r ≤ ‖v-x‖)]

theorem from_light (hf : Density f) (hr : 0 < r) (hh : Light f r κ ε n)
    (x : Velocity) :
    (∫ v in closedBall x r, f v) ≤ 128*(ε*r^κ) := by
  refine (peak_ball hf hr x).trans (mul_le_mul_of_nonneg_left
    (peak_le fun y => ?_) (by norm_num : (0:ℝ) ≤ 128))
  exact (le_mul_of_one_le_left (CapMass.cap_nonneg hf r y)
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))).trans (hh y)

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
