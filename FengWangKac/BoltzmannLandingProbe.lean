import FengWangKac.BoltzmannLandingGuard

/-! # Scalar mass comparisons and time regularity of the cap observable -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

theorem mass_sample (hf : Density f) (hr : 0 < r) (x : Velocity) :
    mass f x r ≤ 2 * sample (CapMass.cap (2*r)) f x := by
  have hi := (probe_cap (by positivity : 0 < 2*r)).int hf x
  rw [mass,← integral_indicator measurableSet_closedBall,sample,← integral_const_mul]
  refine integral_mono (hf.integrable.indicator measurableSet_closedBall) (hi.const_mul _) ?_
  intro v
  dsimp only
  by_cases hv : v ∈ closedBall x r
  · rw [indicator_of_mem hv,← mul_assoc]
    refine le_mul_of_one_le_left (hf.nonneg v) ?_
    rw [mem_closedBall,dist_eq_norm] at hv
    rw [cap_inside (by positivity) (by linarith)]
    have h : ‖v-x‖^2/(2*r)^2 ≤ 1/4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2]
    linarith
  rw [indicator_of_notMem hv]
  exact mul_nonneg (by norm_num) (mul_nonneg (cap_mem _ _).1 (hf.nonneg _))

def probeTime (u : ℝ → Velocity → ℝ) (x : Velocity) (R t : ℝ) :=
  sample (CapMass.cap R) (u t) x

theorem probe_lip (hl : S.Limit φ u) (hr : 0 < r) (x : Velocity) :
    LipschitzOnWith ⟨S.modulus,S.modulus_pos.le⟩ (probeTime u x r) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq]
  exact ((probe_cap hr).sample_dist (hl.density s hs) (hl.density t ht) x).trans
    (hl.lipschitz hs ht)

theorem probe_has (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hr : 0 < r) (ht : 0 < t) (x : Velocity) :
    HasDerivAt (probeTime u x r) (CapMass.motion b γ (u t) x r) t := by
  rw [← flux_test (CapMass.test_int hl hb hν ht.le hr x) (hl.difference_integrable ht.le) hr]
  exact sample_deriv hl ht (probe_cap hr) x

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
