import FengWangKac.BoltzmannUniformCrossingEarly
import FengWangKac.BoltzmannUniformCrossingReduction

/-! # Uniform global control in a strict strip from a polynomial Fisher bound -/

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

open Fisher.PowerWeight

theorem anchor (hν : ν₀ < 1) (hn : 0 < ν₀) :
    ∃ γ₀ σ k, Balance γ₀ ν₀ σ k := by
  obtain ⟨γ₀,hl,hr⟩ := exists_between (max_lt
    (by linarith only [hν] : -3 < -2-ν₀) (by linarith only [hn] : -2-2*ν₀ < -2-ν₀))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hl
  exact ⟨γ₀,Balance.make ⟨h₁,by linarith⟩ (by linarith) (by linarith)⟩

/-- One common polynomial Fisher bound, energy, a velocity moment, and a peak
bound with fixed collision invariants suffice throughout a strict strip. -/
theorem terminal (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hτ : 0 < τ) (w : Velocity) (hI : 0 < I) :
    ∃ j : ℕ, ∀ J > (0:ℝ), ∀ N U : ℝ, 0 < U → ∃ d > (0:ℝ), ∃ M > (0:ℝ),
    ∀ ⦃γ Λ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L → VerySoft γ →
      γ+ν₀ < -2 → -2-d ≤ γ+ν₀ → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      Fisher.information f ≤ I → info j f ≤ J → moment 2 f ≤ I → moment (2*(j+6)) f ≤ N →
      SameMoments f (thermal τ w) → (∀ v, f v ≤ U) →
      Damping.TerminalBound b γ f M := by
  obtain ⟨γ₀,σ,k,H⟩ := anchor hν hb.exponent.1
  obtain ⟨i,hi⟩ := late H hb hτ w I
  obtain ⟨n,hn⟩ := early_separate hb H.soft hν hI
  let j := i+2*(n+1)
  refine ⟨j,fun J hJ' N U hU => ?_⟩
  obtain ⟨s,hs,M,hM,hl⟩ := hi N
  obtain ⟨d,hd,Z,hZ,he⟩ := hn J hJ' N s U hs hU
  refine ⟨min d σ,lt_min hd H.positive,max M Z,hM.trans_le (le_max_left _ _),?_⟩
  intro γ Λ c C a A L f hf hγ hc hδ hg hs' hx hJ h₂ hm hw h₀
  have h₁ : γ₀ ≤ γ := by linarith only [H.sum,hδ,min_le_right d σ]
  have ha := (info_order hf (by unfold j; omega : n ≤ j)).trans hJ
  have hz : Damping.TerminalBound b γ f (max M Z) := by
    intro T c' C' a' A' L' u hu hu₀ v
    have hm' {r : ℕ} (hr : r ≤ j) : moment (2*(r+6)) (u 0) ≤ N := by
      rw [hu₀]
      exact reduce hf hr hm
    rcases le_total T s with ht|ht
    · exact (he ⟨h₁,hγ.2⟩ hg hs' hu ht hc (by rwa [hu₀]) (by rwa [hu₀]) (by rwa [hu₀])
        (hm' (by unfold j; omega)) (by linarith only [hδ,min_le_left d σ])
        (by rwa [hu₀]) v).trans (le_max_right _ _)
    exact (hl ⟨h₁,hγ.2⟩ hg hs' hu (by rwa [hu₀]) (by rwa [hu₀])
      (hm' (by unfold j; omega)) (by rwa [hu₀]) ht v).le.trans (le_max_left _ _)
  exact hz

theorem global_separate (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hτ : 0 < τ) (w : Velocity) (hI : 0 < I) :
    ∃ j : ℕ, ∀ J > (0:ℝ), ∀ N U : ℝ, 0 < U → ∃ d > (0:ℝ), ∃ M > (0:ℝ),
    ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L) (hγ : VerySoft γ),
      γ+ν₀ < -2 → -2-d ≤ γ+ν₀ → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      Fisher.information f ≤ I → info j f ≤ J → moment 2 f ≤ I → moment (2*(j+6)) f ≤ N →
      SameMoments f (thermal τ w) → (∀ v, f v ≤ U) →
      ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded hγ) ∧
        ∀ t ≥ 0, ∀ v, q t v ≤ M := by
  obtain ⟨j,hj⟩ := terminal hb hν hτ w hI
  refine ⟨j,fun J hJ N U hU => ?_⟩
  obtain ⟨d,hd,M,hM,h⟩ := hj J hJ N U hU
  refine ⟨d,hd,M,hM,?_⟩
  intro γ Λ C a L f hf hγ hc hδ hg hs hi hj' h₂ hm hw h₀
  exact (h hf.slice hγ hc hδ hg hs hi hj' h₂ hm hw h₀).global hf hb hγ hg hs

theorem global (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hτ : 0 < τ) (w : Velocity) (hI : 0 < I) :
    ∃ j : ℕ, ∀ N U : ℝ, 0 < U → ∃ d > (0:ℝ), ∃ M > (0:ℝ),
    ∀ ⦃γ Λ C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄ (hf : Datum f C a L) (hγ : VerySoft γ),
      γ+ν₀ < -2 → -2-d ≤ γ+ν₀ → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      info j f ≤ I → moment 2 f ≤ I → moment (2*(j+6)) f ≤ N →
      SameMoments f (thermal τ w) → (∀ v, f v ≤ U) →
      ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded hγ) ∧
        ∀ t ≥ 0, ∀ v, q t v ≤ M := by
  obtain ⟨j,hj⟩ := global_separate hb hν hτ w hI
  refine ⟨j,fun N U hU => ?_⟩
  obtain ⟨d,hd,M,hM,h⟩ := hj I hI N U hU
  refine ⟨d,hd,M,hM,?_⟩
  intro γ Λ C a L f hf hγ hc hδ hg hs hi
  exact h hf hγ hc hδ hg hs ((information_le hf.slice j).trans hi) hi

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
