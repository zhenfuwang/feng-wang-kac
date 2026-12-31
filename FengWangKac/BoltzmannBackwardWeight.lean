import FengWangKac.BoltzmannBackwardInterpolate
import FengWangKac.BoltzmannHSLhScale

/-! # Recovering the Morrey velocity weight from high moments -/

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

theorem weighted (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hj₀ : κ < j₀) (hK : 0 < K) (he : 0 < ε) (f : Velocity → ℝ) (T : ℝ) :
    ∃ s₀ > (0:ℝ), ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
      ∀ t ∈ Icc 0 τ, ∀ v, (∀ r : ℝ, 0 < r → r ≤ 1 → Morrey.mass v r (u t) ≤ K*r^j₀) →
        ∀ s, 0 < s → s ≤ s₀ → Morrey.mass v s (u t) ≤ ε/bracket v^6 * s^κ := by
  let δ := (j₀-κ)/2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((κ+δ)/δ)
  have hz : κ+δ ≤ δ*n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hn).le
  let j := 3*n+2
  have hj : 2*(j+1) = 6*(n+1) := by unfold j; omega
  let B := 2^(6*(n+1)) * Continuation.cap b γ f T j
  obtain ⟨r₀,hr,h₁,h₀⟩ := Fisher.Clipped.small_factor hδ he (K + |B|)
  refine ⟨r₀,hr,?_⟩
  intro τ c C a A L u hT h0 hu t ht v hm s hs hs'
  have hs₁ := hs'.trans h₁
  have hv := bracket_pos v
  have hf := hu.slice t ht
  have hM := Continuation.moments hu hb hγ hg hd hT j t ht
  rw [h0,hj] at hM
  have ht' := (Fisher.Clipped.mass_tail hf hs₁ (show 0 < 6*(n+1) by omega) v).trans
    (mul_le_mul_of_nonneg_left hM (by positivity))
  rw [pow_mul] at ht'
  have hm' : 0 ≤ Morrey.mass v s (u t) := integral_nonneg (Morrey.local_nonneg hf.density v s)
  have h₃ : Morrey.mass v s (u t) ≤ K * s^(κ+δ+δ) := by
    rw [show κ+δ+δ = j₀ by unfold δ; ring]
    exact hm s hs hs₁
  have hx := Fisher.Clipped.interpolate hz ⟨hs,hs₁⟩ (pow_pos hv 6) hm'
    hK.le (abs_nonneg B) h₃ (ht'.trans (le_abs_self B))
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hv 6),mul_comm _ (bracket v ^ 6)]
  exact hx.trans (mul_le_mul_of_nonneg_right (h₀ s ⟨hs,hs'⟩) (by positivity))

end Continuation.Backward
end FengWangKac.Boltzmann
