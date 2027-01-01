import FengWangKac.BoltzmannUniformCrossingSlice
import FengWangKac.BoltzmannCompactChaosBound
import FengWangKac.BoltzmannHSLnGap

/-! # Uniform relaxation on long stopped intervals with prescribed momentum and energy -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace UniformCrossing
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}

theorem entropy_bound (hf : LogSlice f c C a A L) (hτ : 0 < τ)
    (hm : SameMoments f (thermal τ w)) (h₃ : Expected volume (fun v => f v^3) B) :
    velocityEntropy f (thermal τ w) ≤ (2 + entropyCost (thermal τ w) B)/2 := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hτ w
  have he : (∫ v, log (thermal τ w v) * f v) =
      ∫ v, log (thermal τ w v) * thermal τ w v := by
    rw [log_thermal_mean hτ w hf.density hf.bounds,log_thermal_mean hτ w hg.density hg.bounds,
      hm.mass,hm.energy,hm.momentum]
  linarith only [entropy_budget hf.density hg.density hf.bounds hg.bounds he h₃ zero_le_one,
    CompactChaos.diameter hf.density hg.density]

theorem uniform_relaxation (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀)
    (hτ : 0 < τ) (w : Velocity) (I N : ℝ) (hε : 0 < ε) :
    ∃ s > (0:ℝ), ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I →
      moment (2*(4+6)) (u 0) ≤ N → SameMoments (u 0) (thermal τ w) →
      s ≤ T → velocityEntropy (u T) (thermal τ w) < ε := by
  obtain ⟨K,_,hk⟩ := Uniform.moments hb h₀ 4 I N
  obtain ⟨s,hs,h⟩ := stopped_relaxation hb hτ w (1+I) (cube I) K
    ((2 + entropyCost (thermal τ w) (cube I))/2) hε
  refine ⟨s,hs,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu hi hp hm ht
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have hc (t) (ht : t ∈ Icc 0 T) : Expected volume (fun v => u t v^3) (cube I) :=
    (Fisher.regular_cubic hu hb hsoft hg hd ht).trans (Uniform.cubic_cap hi)
  refine h hb.folded (fun _ => le_rfl) hsoft hu ?_
    (entropy_bound hu.initial hτ hm (hc _ (left_mem_Icc.mpr hu.time))) ht
  intro t ht'
  have hf := hu.slice _ ht'
  have he := LongTime.moments hu hb.folded hsoft ht'
  have hj := (Fisher.regular_antitone hu hb hsoft hg hd (left_mem_Icc.mpr hu.time)
    ht' ht'.1).trans hi
  exact ⟨⟨_,_,_,_,_,hf⟩,⟨he.mass.trans hm.mass,fun ξ => (he.momentum ξ).trans (hm.momentum ξ),
    he.energy.trans hm.energy⟩,translation (Appendix.slice_c1 hf)
      (Fisher.Temporal.slope_expected hf hj),hc t ht',weight_int hf (by decide),
      hk hγ hg hd hu hi hp t ht'⟩

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
