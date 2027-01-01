import FengWangKac.BoltzmannFisherCreationSelection
import FengWangKac.BoltzmannHSLpBackward
import FengWangKac.BoltzmannUniformCrossingBudget

/-! # Creation of all polynomial Fisher weights away from the initial time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace FisherCreation
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}
open Fisher
variable {c₀ a₀ C₁ A₁ C₂ A₂ I₁ I₂ E₀ E₁ χ₁ τ₁ T₁ α₁ p₁ ρ₁ δ₁ d₂ G₁ : ℝ}
variable {F : ℝ → ℝ}

open Appendix.Regularized

theorem weighted (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (j : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ c₀ A₀ B : ℝ, 0 < c₀ → 0 < A₀ → 0 < B →
      ∀ t > (0:ℝ), ∃ P > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ 1 →
      (∀ t ∈ Icc 0 T, ∀ v, bell c₀ A₀ v ≤ u t v) →
      (∀ t ∈ Icc 0 T, moment n (u t) ≤ B) →
      t ≤ T → PowerWeight.info j (u T) ≤ P := by
  obtain ⟨i,hi,he⟩ := selection hb j
  let m := 2*(2*(j+1)+6)
  refine ⟨max i m,hi.trans_le (le_max_left _ _),?_⟩
  intro c₀ A₀ B hc ha hB t ht
  obtain ⟨K,hK,hk⟩ := he c₀ A₀ B hc ha hB t ht
  obtain ⟨P,hP,_,_,hp⟩ := UniformCrossing.weighted_budget hb h₀ hν hK zero_lt_one j B
  refine ⟨P,hP,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu hT hl hm ht'
  have h₁ (s) (hs : s ∈ Icc 0 T) {n : ℕ} (hn : n ≤ max i m) : moment n (u s) ≤ B :=
    (Uniform.moment_le (hu.slice _ hs) (hi.trans_le (le_max_left _ _)) hn).trans (hm s hs)
  obtain ⟨s,hs,hs'⟩ := hk ⟨h₀.1.trans_le hγ.1,hγ.2⟩ hg hd hu hT hl
    (fun r hr => h₁ r hr (le_max_left _ _)) ht'
  have hx : s ∈ Icc (0:ℝ) T := ⟨(half_pos (ht.trans_le ht')).le.trans hs.1,hs.2⟩
  have hz := shifted_log hu hx
  have hw := h₁ s hx (le_max_right _ m)
  have hpp := (hp hγ hg hd hz ((sub_le_self _ hx.1).trans hT)
    (by simpa only [translateTime,add_zero] using hs')
    (by simpa only [translateTime,add_zero] using hw)).1 _ (right_mem_Icc.mpr hz.time)
  simpa only [translateTime,add_sub_cancel] using hpp

end FisherCreation
end FengWangKac.Boltzmann.Continuation.Partial
