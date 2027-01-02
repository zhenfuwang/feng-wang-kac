import FengWangKac.BoltzmannRadialPressureToll
import FengWangKac.BoltzmannRadialPressureGain

/-! # Charging the exceptional annuli to a finite critical mass budget -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace RadialPressure
open AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O O₁ O₂ : Orthogonal} {ξ' ζ d' : Direction} {o z' : Velocity}

theorem triple_mono (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (x : Velocity) :
    triple f x κ (2*r) ≤ triple f x κ r := by
  rw [← sub_nonneg,triple_step,layer hf hk (by positivity) (by linarith)]
  exact integral_nonneg (outer_nonneg hf _ _ _)

theorem triple_nonneg (hf : Density f) (x : Velocity) (κ r : ℝ) :
    0 ≤ triple f x κ r := by
  have h (a : ℝ) : 0 ≤ tail f x κ a := integral_nonneg (outer_nonneg hf x κ a)
  unfold triple
  exact add_nonneg (add_nonneg (h _) (h _)) (h _)

theorem triple_bound (h : Mass f κ K) (hk : 0 < κ) (hr : 0 < r) (x : Velocity) :
    triple f x κ r ≤ 3 * tail f x κ r + K*2^κ := by
  have hp := price h hk (by positivity : 0 < r/2) x
  rw [show 2*(r/2) = r by ring] at hp
  have hi : tail f x κ (2*r) ≤ tail f x κ r := by
    rw [← sub_nonneg,layer h.density hk hr (by linarith)]
    exact integral_nonneg (outer_nonneg h.density _ _ _)
  unfold triple
  linarith only [hp,hi]

theorem Comparable.all_layers (h : Comparable f o D) (hm : Mass f κ K) (hD : 0 < D)
    (hk : 0 < κ) (hr : 0 < r) (hθ : 0 < θ) (hu : θ ≤ 1/65536)
    (x : Velocity) (e : Direction) :
    part f x e κ θ r - part f x e κ θ (2*r) ≤
      cost D κ*θ*(triple f x κ r - triple f x κ (2*r)) +
      K*2^κ*(toll ‖x-o‖ r - toll ‖x-o‖ (2*r)) := by
  have hK := hm.pos
  by_cases ha : ‖x-o‖ ≤ r/4 ∨ 4*r ≤ ‖x-o‖
  · exact (h.step hm.density hD hk hr hθ hu ha e).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (sub_nonneg.mpr (toll_mono (norm_nonneg _) hr))))
  push Not at ha
  have h₁ := toll_step hr ha.1 ha.2
  have h₂ : 0 ≤ cost D κ*θ*(triple f x κ r - triple f x κ (2*r)) :=
    mul_nonneg (mul_pos (cost_pos hD κ) hθ).le
      (sub_nonneg.mpr (triple_mono hm.density hk hr x))
  refine (part_le hm.density hk hr x e θ).trans (le_trans ?_
    (le_add_of_nonneg_left h₂))
  have hv : (∫ w in shell x e θ r, f w) ≤ ∫ w in closedBall x (2*r), f w :=
    setIntegral_mono_set hm.density.integrable.integrableOn (ae_of_all _ hm.density.nonneg)
      (Eventually.of_forall fun _ hw => hw.1.2)
  refine (mul_le_mul_of_nonneg_left (hv.trans (hm.ball _ (by positivity) x))
    (by positivity)).trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) h₁))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,Real.rpow_neg hr.le]
  field_simp
  exact le_rfl

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
