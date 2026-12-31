import FengWangKac.BoltzmannHSLmTrace

/-! # Passage of positive budgets under pointwise limits -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {P : E → ℝ} {V : ℕ → E → ℝ}

theorem expected_frequently (hi : ∀ n, Integrable (V n) μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ V n x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 (P x)))
    (hk : ∃ᶠ n in atTop, (∫ x, V n x ∂μ) ≤ K) :
    Expected μ P K := by
  obtain ⟨n,h⟩ := hk.exists
  have hK := (integral_nonneg_of_ae (hn n)).trans h
  have hh : liminf (fun n => ENNReal.ofReal (∫ x, V n x ∂μ)) atTop ≤ ENNReal.ofReal K :=
    liminf_le_of_frequently_le (hk.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
  obtain ⟨hp,he⟩ := KacDiagonal.fatou_limit hi hn hl (hh.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hp,(ENNReal.ofReal_le_ofReal_iff hK).mp (he.trans hh)⟩

theorem expected_limit (h : ∀ n, Expected μ (V n) K)
    (hn : ∀ n x, 0 ≤ V n x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => V n x) atTop (𝓝 (P x))) :
    Expected μ P K :=
  expected_frequently (fun n => (h n).integrable) (fun n => ae_of_all _ (hn n)) hl
    (Frequently.of_forall fun n => (h n).le)

namespace Scheme.Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem cubic (ht : 0 ≤ t) :
    Expected volume (fun v => u t v ^ 3) (Fisher.cubicCap f) :=
  expected_limit (fun n => S.cubic (φ n) ht)
    (fun n v => (pow_pos ((S.positive (φ n) ht).pos v) _).le)
    ((h.pointwise t ht).mono fun _ hx => hx.pow _)

theorem moment (k : ℕ) (hk : 0 < k) :
    ∃ K > (0:ℝ), ∀ t ≥ 0, Expected volume (Relaxation.weight k (u t)) K := by
  obtain ⟨K,hK,hh⟩ := S.moments k
  refine ⟨K,hK,fun t ht => ?_⟩
  have he (n : ℕ) : Expected volume (Relaxation.weight k (S.path (φ n) t)) K := by
    obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
    exact ⟨Relaxation.weight_int hs hk,hh (φ n) t ht⟩
  exact expected_limit he
    (fun n => Relaxation.weight_nonneg (S.positive (φ n) ht) k)
    ((h.pointwise t ht).mono fun _ hx => hx.const_mul _)

theorem lipschitz (hs : 0 ≤ s) (ht : 0 ≤ t) :
    velocityL1 (u s) (u t) ≤ S.modulus * |s-t| := by
  have ha (t : ℝ) (ht : 0 ≤ t) :=
    (embed_tendsto (seq := fun n => S.path (φ n) t)
      (fun n => (S.positive (φ n) ht).integrable) (h.density t ht).integrable).mpr
      (h.strong t ht)
  rw [← dist_embed (h.density s hs).integrable (h.density t ht).integrable]
  exact le_of_tendsto' ((ha s hs).dist (ha t ht)) fun n => S.embedded (φ n) hs ht

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
