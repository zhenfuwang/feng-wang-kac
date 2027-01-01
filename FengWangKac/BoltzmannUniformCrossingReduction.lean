import FengWangKac.BoltzmannUniformCrossingLate

/-! # A common finite time suffices for global regularity and entropic chaos -/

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

theorem finite_horizon (H : Balance γ₀ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hτ : 0 < τ) (w : Velocity) (I : ℝ) :
    ∃ n : ℕ, ∀ N : ℝ, ∃ t₀ > (0:ℝ), ∃ M > (0:ℝ),
    ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L) (hγ : VerySoft γ),
      γ₀ ≤ γ → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      Fisher.information f ≤ I → moment 2 f ≤ I → moment (2*(n+6)) f ≤ N →
      SameMoments f (thermal τ w) →
      ∀ ⦃c C₀ a₀ A L₀ : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
        LogSolution b γ u t₀ c C₀ a₀ A L₀ → u 0 = f →
        ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded hγ) ∧
          EqOn q u (Icc 0 t₀) ∧ ∀ t ≥ t₀, ∀ v, q t v < M := by
  obtain ⟨n,h⟩ := late H hb hτ w I
  refine ⟨n,fun N => ?_⟩
  obtain ⟨t₀,ht,M,hM,ha⟩ := h N
  refine ⟨t₀,ht,M,hM,?_⟩
  intro γ Λ C a L f hf hγ he hg hd hi h₂ hn hw c C₀ a₀ A L₀ u hu hu₀
  have hlate {T c C a A L} {q : ℝ → Velocity → ℝ} (hq : LogSolution b γ q T c C a A L)
      (h₀ : q 0 = f) (hT : t₀ ≤ T) :=
    ha ⟨he,hγ.2⟩ hg hd hq (by rwa [h₀]) (by rwa [h₀]) (by rwa [h₀]) (by rwa [h₀]) hT
  have hh : Damping.TerminalBound b γ f (max C₀ M) := by
    intro T c' C' a' A' L' q hq hq₀ v
    rcases le_total t₀ T with hT|hT
    · exact (hlate hq hq₀ hT v).le.trans (le_max_right _ _)
    have hr : T ∈ Icc 0 t₀ := ⟨hq.time,hT⟩
    rw [regular_unique hq (restrict_solution hu hr) hb.folded hγ
      (hq₀.trans hu₀.symm) (right_mem_Icc.mpr hq.time)]
    exact ((hu.slice T hr).bounds.upper_const v).trans (le_max_left _ _)
  obtain ⟨q,hq,hc,_⟩ := hh.global hf hb hγ hg hd
  refine ⟨q,hq,hc,?_,?_⟩
  · obtain ⟨_,_,_,_,hr⟩ := hc.solution t₀ ht.le
    exact fun _ h => regular_unique hr hu hb.folded hγ (hc.initial.trans hu₀.symm) h
  intro t ht'
  obtain ⟨_,_,_,_,hr⟩ := hc.solution t (ht.le.trans ht')
  exact hlate hr hc.initial ht'

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
