import FengWangKac.BoltzmannUniformCrossingRelaxation
import FengWangKac.BoltzmannHSLlPeak

/-! # Choosing the moment order before the entry height -/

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

open Damping

theorem threshold (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (I : ℝ) :
    ∃ n : ℕ, ∀ U P : ℝ, ∃ M > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ ⦃γ Λ τ c C a A L s : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄ ⦃w : Velocity⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u τ c C a A L → Fisher.information (u 0) ≤ I →
      moment (2*(n+6)) (u 0) ≤ P → s ∈ Icc 0 τ →
      (∀ y, u s y ≤ U) → velocityEntropy (u s) (thermal T w) ≤ η →
      ∀ t ∈ Icc s τ, ∀ y, u t y < M := by
  obtain ⟨γ₁,n,α,h⟩ := split_exists h₀
  refine ⟨n,fun U P => ?_⟩
  obtain ⟨K,_,hk⟩ := Uniform.moments hb h₀ n I P
  obtain ⟨M,hM,hU,δ,hδ,hm⟩ := h.height hb K (sobolevFactor ^ 6 * (I / 4) ^ 3) K U
    (thermalScale T)
  refine ⟨M,hM,δ^2/2,by positivity,?_⟩
  intro γ Λ τ c C a A L s u w hγ hg hd hu hI hP hs hi he
  have hγ' : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  refine below hu hb.folded hγ' hs hM (fun v => (hi v).trans_lt hU) ?_
  intro r hr v hv hh
  have hr' : r ∈ Icc 0 τ := ⟨hs.1.trans hr.1.le,hr.2⟩
  have hf := hu.slice r hr'
  have hK := hk hγ hg hd hu hI hP r hr'
  have hn := h.degree
  have h₂ := (Uniform.moment_le hf (by omega : 0 < n) (by omega : 2 ≤ n)).trans hK
  have ht := thermal_density hT w
  refine hm hγ' hγ.1 hf ⟨weight_int hf (by omega),hK⟩ ⟨weight_int hf (by decide),h₂⟩
    ((Fisher.regular_cubic hu hb hγ' hg hd hr').trans (Uniform.cubic_cap hI)) ht.integrable
    (fun y => (ht.pos y).le) ?_ (remain_near hu hb.folded hγ' hT hδ hs he ⟨hr.1.le,hr.2⟩) hv hh
  intro y
  unfold thermal bell
  exact mul_le_of_le_one_right (thermalScale_pos hT).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (sq_nonneg _)))

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
