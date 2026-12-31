import FengWangKac.BoltzmannSliceBoundPeak

/-! # A uniform weighted critical mass estimate from power growth -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SliceBound

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Relaxation Fisher.LocalCap
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}

theorem weighted (S : Scheme b γ f) (hj₀ : κ < j₀) (hK : 0 < K) (he : 0 < ε) :
    ∃ s₀ > (0:ℝ), ∀ i t, 0 ≤ t → ∀ v,
      (∀ r : ℝ, 0 < r → r ≤ 1 → Morrey.mass v r (S.path i t) ≤ K*r^j₀) →
      ∀ s, 0 < s → s ≤ s₀ → Morrey.mass v s (S.path i t) ≤ ε/bracket v^6 * s^κ := by
  let δ := (j₀-κ)/2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((κ+δ)/δ)
  have hz : κ+δ ≤ δ*n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hn).le
  obtain ⟨W,_,hw⟩ := S.moments (6*(n+1))
  let B := 2^(6*(n+1)) * W
  obtain ⟨r₀,hr,h₁,h₀⟩ := Fisher.Clipped.small_factor hδ he (K + |B|)
  refine ⟨r₀,hr,?_⟩
  intro i t ht v hm s hs hs'
  have hs₁ := hs'.trans h₁
  have hv := bracket_pos v
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice i ht
  have hM := hw i t ht
  have ht' := (Fisher.Clipped.mass_tail hf hs₁ (show 0 < 6*(n+1) by omega) v).trans
    (mul_le_mul_of_nonneg_left hM (by positivity))
  rw [pow_mul] at ht'
  have hm' : 0 ≤ Morrey.mass v s (S.path i t) := integral_nonneg (Morrey.local_nonneg hf.density v s)
  have h₃ : Morrey.mass v s (S.path i t) ≤ K * s^(κ+δ+δ) := by
    rw [show κ+δ+δ = j₀ by unfold δ; ring]
    exact hm s hs hs₁
  have hx := Fisher.Clipped.interpolate hz ⟨hs,hs₁⟩ (pow_pos hv 6) hm'
    hK.le (abs_nonneg B) h₃ (ht'.trans (le_abs_self B))
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hv 6),mul_comm _ (bracket v ^ 6)]
  exact hx.trans (mul_le_mul_of_nonneg_right (h₀ s ⟨hs,hs'⟩) (by positivity))

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
