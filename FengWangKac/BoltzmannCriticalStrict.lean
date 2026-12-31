import FengWangKac.BoltzmannCriticalInterpolation
import FengWangKac.BoltzmannCriticalPeaks

/-! # A strict unweighted power criterion for global particle estimates -/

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

def BoundedPower (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T η : ℝ) : Prop :=
  ∃ K, ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
    τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
    ∀ t ∈ Icc 0 τ, Expected volume (fun w => u t w ^ η) K

theorem BoundedPower.tight (hh : BoundedPower b γ f T η)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hρ : 1 < ρ) (hη : ρ < η) (χ : ℝ) :
    Tight b γ f T χ ρ := by
  obtain ⟨δ,hδ,s,hs,he⟩ := select_exponents hρ hη
  obtain ⟨n,hn⟩ := choose_order hs.1 (χ+3*δ)
  obtain ⟨K,hK⟩ := hh
  intro ε hε
  obtain ⟨L,hL,hl⟩ := select_level hδ hε (cap b γ f T n + K)
  refine ⟨L,hL,?_⟩
  intro τ c C a A L' u hT h0 hu t ht
  have hf := hu.slice t ht
  have hi : Expected volume (Relaxation.weight (2*(n+1)) (u t)) (cap b γ f T n) := by
    rw [← h0]
    exact ⟨Relaxation.weight_int hf (by omega : 0 < 2*(n+1)),moments hu hb hγ hg hd hT n t ht⟩
  have hw := ((hi.add (hK hT h0 hu t ht)).scale (by positivity : 0 ≤ (L^δ)⁻¹)).trans hl
  refine hw.mono (high_measurable hf.continuous _ _ _) (high_nonneg hf.density _ _ _) ?_
  intro w
  refine (truncate hf.density hL hδ χ ρ w).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left (interpolate hf.density ⟨hs.1.le,hs.2⟩ hn η w)
    (by positivity)

theorem strict (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : γ + ν₀ ≤ -2)
    (hh : ∀ T > 0, ∃ η > 3/(3+γ+ν₀), BoundedPower b γ f T η) :
    ∃ u, Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) := by
  apply rates hf hb hγ hg hd hs
  intro T hT
  obtain ⟨η,hη,hp⟩ := hh T hT
  exact hp.tight hb hγ hg hd (balance hγ hb.exponent.1 hs).power hη _

end Critical
end Continuation
end FengWangKac.Boltzmann
