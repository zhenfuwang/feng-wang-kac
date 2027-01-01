import FengWangKac.BoltzmannMassCrossingRestart
import FengWangKac.BoltzmannMassCrossingEnvelope

/-! # Join initial smoothing and late continuation with the full particle conclusions -/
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
namespace MassCrossing
open KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized

def Outcome (b : Angular) (γ ν₀ κ C a L B V : ℝ) (f : Velocity → ℝ)
    (hf : Datum f C a L) (hb : b.Folded) (hγ : VerySoft γ) :=
  let Z := particles hf.slice hb hγ
  ∃ q, ISV.Conclusions b γ f C a q Z ∧ Relaxes q (equilibriumDensity f) ∧
    UniformFloor q ∧ UniformChaos Z q ∧
    (∀ t ≥ 0, ∀ r > (0:ℝ), ∀ x, (∫ v in closedBall x r, q t v) ≤ B*r^κ) ∧
    ∀ t > 0, ∀ v, q t v ≤ SharpCooling.upper ν₀ κ V t

theorem restart (hf : Datum f C a₁ L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : LogSolution b γ u T c C₁ a₂ A L₂) (hi : u 0 = f)
    (hκ : κ ∈ Ico (2:ℝ) 3) (hU : 1 ≤ U) (hZ : 0 < Z)
    (hcuts : ∀ t ∈ Icc 0 T, CapMass.Growth (u t) 0 U κ)
    (hcool : ∀ s ∈ Ioc (0:ℝ) T, ∀ v, u s v ≤ SharpCooling.upper ν₀ κ V s)
    (hz : Damping.TerminalBound b γ (u T) Z) :
    Outcome b γ ν₀ κ C a₁ L (128*max U (π*4/3*Z)) (max V Z) f hf hb.folded hγ := by
  obtain ⟨q,hq,hr,heq,htail⟩ := BalanceTail.Cooling.UniformData.restart hf hb hγ hg hd hu hi hz
  refine ⟨q,⟨hr.initial,hq,hr.unique,hr.estimates,hr.fisher,hr.short⟩,
    hr.entropy,hr.lower,hr.chaos,?_,?_⟩
  · intro t ht r hr' x
    obtain ⟨c',C',a',A',h⟩ := hr.solution t ht
    have hq' := SharpCooling.density (h.slice _ (right_mem_Icc.mpr ht))
    have hh : CapMass.Growth (q t) 0 (max U (π*4/3*Z)) κ := by
      rcases le_total t T with ht'|ht'
      · rw [heq ⟨ht,ht'⟩]
        exact fun s hs hs' hu' => (hcuts _ ⟨ht,ht'⟩ _ hs hs' hu').trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have hh := CapMass.of_bounded hq' (ae_of_all _ (htail t ht')) hZ.le hκ.2.le
      exact fun s hs hs' hu' => (hh _ hs hs' hu').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact hh.ball hq' (hU.trans (le_max_left _ _)) (by linarith only [hκ.1]) x r hr' hr'.le
  intro t ht v
  rcases le_total t T with ht'|ht'
  · rw [heq ⟨ht.le,ht'⟩]
    exact (hcool t ⟨ht,ht'⟩ v).trans (max_le_max (le_max_left _ _) le_rfl)
  exact (htail _ ht' v).trans ((le_max_right _ _).trans (le_max_left _ _))

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
