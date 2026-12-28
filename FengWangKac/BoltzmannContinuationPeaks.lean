import FengWangKac.BoltzmannContinuationAbsorption

/-! # A height threshold uniform over all stopped solutions from the same datum -/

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

def PeakBound (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T m : ℝ) : Prop :=
  ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
    τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
    ∀ t ∈ Icc 0 τ, ∀ v, (∀ w, u t w ≤ u t v) → m ≤ u t v →
      softQ b γ (u t) v ≤ 2*b.betaTwo*u t v

theorem peaks (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : -2 < γ + ν₀) (f : Velocity → ℝ) (T : ℝ) :
    ∃ m : ℝ, 0 < m ∧ PeakBound b γ f T m := by
  obtain ⟨E⟩ := scales hγ hs
  obtain ⟨R,U,hh⟩ := cuts (moment 2 f) (Fisher.cubicCap f)
  obtain ⟨K',hi⟩ := uniform_weighted hb hγ hg hd f T E.χ E.power
  obtain ⟨m,hp,hm⟩ := threshold E b hb.lower_pos hh.radius hh.angular K'
  refine ⟨m,hp,?_⟩
  intro τ c C a A L u hT h0 hu t ht v hv he
  obtain ⟨ha,he'⟩ := hm _ he
  have hf := hu.slice t ht
  have hk : Expected volume (Relaxation.weight 2 (u t)) (moment 2 f) := by
    rw [← h0]
    exact ⟨Relaxation.weight_int hf (by decide : 0 < 2),
      (energy_conserved hf hu.initial (LongTime.moments hu hb.folded hγ ht)).le⟩
  have hB := Fisher.regular_cubic hu hb hγ hg hd ht
  rw [h0] at hB
  exact absorb_peak (hf.density.pos v) (pow_pos (bracket_pos v) 3) b.second_pos.le he'
    (E.loss hγ hf.density hf.continuous hv (hi hT h0 hu t ht) v)
    (hh.collision hγ hb hf hv hk hB ha)

end Continuation

end FengWangKac.Boltzmann
