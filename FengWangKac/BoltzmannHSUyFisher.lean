import FengWangKac.BoltzmannHSUyAbsorption
import FengWangKac.BoltzmannHSEwCubic
import FengWangKac.BoltzmannCriticalPeaks

/-! # High-velocity peak control on a finite horizon from weighted Fisher propagation -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Critical

theorem cubic_eq (f : Velocity → ℝ) :
    (fun v => Fisher.Weighted.weight v ^ 3 * f v ^ 3) = velocityCube f := by
  funext v
  rw [velocityCube,Fisher.Weighted.weight,show 12=2*2*3 by decide,pow_mul,pow_mul,bracket_sq]

theorem high_velocity_peaks (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ = -2) (hw : Fisher.Weighted.WorkBound b γ ν₀ K n)
    (f : Velocity → ℝ) (T : ℝ) :
    ∃ R m : ℝ, 0 < R ∧ 0 < m ∧
      ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
        ∀ t ∈ Icc 0 τ, ∀ v, (∀ w, u t w ≤ u t v) → R ≤ bracket v → m ≤ u t v →
          softQ b γ (u t) v ≤ 2*b.betaTwo*u t v := by
  obtain ⟨B,_,hB⟩ := hw.uniform hb hγ hg hd f T
  obtain ⟨R,m,hR,hm,ha⟩ := high_velocity hγ hb hc (moment 2 f) B
  refine ⟨R,m,hR,hm,?_⟩
  intro τ c C a A L u hT h0 hu t ht v hv
  have hf := hu.slice t ht
  have hk : Expected volume (Relaxation.weight 2 (u t)) (moment 2 f) := by
    rw [← h0]
    exact ⟨Relaxation.weight_int hf (by decide : 0 < 2),
      (energy_conserved hf hu.initial (LongTime.moments hu hb.folded hγ ht)).le⟩
  have hh := (hB hT h0 hu t ht).2
  rw [cubic_eq] at hh
  exact ha hf hv hk hh

end Critical
end Continuation
end FengWangKac.Boltzmann
