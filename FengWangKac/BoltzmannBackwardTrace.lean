import FengWangKac.BoltzmannBackwardExclusion

/-! # Quantitative concentration at the first possible singular time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem parameters (H : Partial.Balance γ ν₀ σ₀ k₀) (hm : 2+σ₀ < m)
    (h : (2+σ₀)*(ν₀+σ₀) < m*(ν₀-σ₀)) :
    ∃ δ p₀ : ℝ, -2-γ < δ ∧ δ ≤ 1 ∧ ν₀ < δ ∧ 0 < p₀ ∧ p₀ < (ν₀-σ₀)/(1-σ₀) ∧
      (2+σ₀) * δ < (3-(2+σ₀)) * p₀ * m := by
  have hk : 0 < 2+σ₀ := by linarith [H.positive]
  have hm' := hk.trans hm
  have hx : 0 < 1-σ₀ := by linarith [H.gap,H.angle.2]
  have hi : ν₀+σ₀ < min 1 (m*(ν₀-σ₀)/(2+σ₀)) := lt_min
    (by linarith [H.soft.1,H.sum]) ((lt_div_iff₀ hk).mpr (by linarith only [h]))
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hi
  obtain ⟨hu,hd⟩ := lt_min_iff.mp hδ'
  have ha : ν₀ < δ := by linarith [H.positive]
  have hd' := H.angle.1.trans ha
  have hh : (2+σ₀)*δ/m/(1-σ₀) < (ν₀-σ₀)/(1-σ₀) := by
    apply (div_lt_div_iff_of_pos_right hx).mpr
    rw [div_lt_iff₀ hm']
    linarith only [(lt_div_iff₀ hk).mp hd]
  obtain ⟨p,hp,hp'⟩ := exists_between hh
  refine ⟨δ,p,by linarith [H.sum],hu.le,ha,lt_trans (by positivity) hp,hp',?_⟩
  linarith only [(div_lt_iff₀ hm').mp ((div_lt_iff₀ hx).mp hp)]

/-- At the first singular time T, every viscosity limit violates every
uniform power bound on its smoothed ball masses of order strictly above
(2+σ₀)(ν₀+σ₀)/(ν₀-σ₀). -/
theorem concentration (hf : Datum f C a L) (hP : P.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hΛ : γ^2 ≤ 4*Λ)
    (H : Partial.Balance γ ν₀ σ₀ k₀) (h : (2+σ₀)*(ν₀+σ₀) < m*(ν₀-σ₀))
    (hl : FiniteLife b γ f T) : ¬ Growth (u T) m := by
  have hm : 2+σ₀ < m := by
    apply (mul_lt_mul_iff_left₀ (sub_pos.mpr H.gap)).mp
    linarith only [h,mul_pos (show 0 < 2+σ₀ by linarith [H.positive]) H.positive]
  obtain ⟨δ,p,hd,hu,ha,hp,hp',hc⟩ := parameters H hm h
  exact exclusion hf hP hb hg hΛ hd hu ha (by linarith [H.positive] : 0 < 2+σ₀)
    (by linarith [H.sum]) hp (Peaks.budget H hb hP hl.1.le hp hp') hm hc hl

theorem unbounded (hf : Datum f C a L) (hP : P.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hΛ : γ^2 ≤ 4*Λ)
    (H : Partial.Balance γ ν₀ σ₀ k₀) (h : (2+σ₀)*(ν₀+σ₀) < 3*(ν₀-σ₀))
    (hl : FiniteLife b γ f T) (M : ℝ) : ¬∀ᵐ v, u T v ≤ M := by
  intro hM
  exact concentration hf hP hb hg hΛ H h hl
    (growth_of_bounded (hP.density T hl.1.le) (le_max_right M 0)
      (hM.mono fun v hv => hv.trans (le_max_left _ _)))

end Continuation.Backward
end FengWangKac.Boltzmann
