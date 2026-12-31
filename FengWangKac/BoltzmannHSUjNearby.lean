import FengWangKac.BoltzmannHSUjBound
import FengWangKac.BoltzmannStabilityNeighborhood

/-! # Uniform peak control in a fixed L¹ neighborhood of a bounded reference path -/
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
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

theorem nearby (hq : Regular b γ₁ q) (hr : Bounded q)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h₀ : VerySoft γ₀) (f : Velocity → ℝ)
    (hcap : ∀ y, f y ≤ U) :
    ∃ M > (0:ℝ), ∃ δ > (0:ℝ),
      ∀ ⦃γ Λ τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u τ c C a A L → u 0 = f →
      (∀ t ∈ Icc 0 τ, velocityL1 (u t) (q t) ≤ δ) →
      ∀ t ∈ Icc 0 τ, ∀ y, u t y < M := by
  obtain ⟨R,_,hR⟩ := hr
  obtain ⟨γ₂,n,α,h⟩ := Damping.split_exists h₀
  obtain ⟨K,_,hk⟩ := Uniform.moments hb h₀ n (Fisher.information f) (moment (2*(n+6)) f)
  obtain ⟨M,hM,hU,δ,hδ,hm⟩ := h.height hb K (Fisher.cubicCap f) K U R
  refine ⟨M,hM,δ,hδ,?_⟩
  intro γ Λ τ c C a A L u hγ hg hd hu hi hs
  subst f
  have hγ' : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  refine Damping.below hu hb.folded hγ' (left_mem_Icc.mpr hu.time) hM
    (fun v => (hcap v).trans_lt hU) ?_
  intro r hr v hv hh
  have hr' := Ioc_subset_Icc_self hr
  have hf := hu.slice r hr'
  have hK := hk hγ hg hd hu le_rfl le_rfl r hr'
  have hn := h.degree
  have h₂ := (Uniform.moment_le hf (by omega : 0 < n) (by omega : 2 ≤ n)).trans hK
  have ht := hq.density hr.1.le
  exact hm hγ' hγ.1 hf ⟨weight_int hf (by omega),hK⟩ ⟨weight_int hf (by decide),h₂⟩
    (Fisher.regular_cubic hu hb hγ' hg hd hr') ht.integrable
    (fun y => (ht.pos y).le) (hR r hr.1.le) (hs r hr') hv hh

end Late
end Continuation
end FengWangKac.Boltzmann
