import FengWangKac.BoltzmannThermalCoolingThreshold

/-! # Smoothing of all solutions with a common weak distribution bound -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}

theorem invert (hy : 0 < y) (hm : 0 < M) (ha : 0 < α) (ht : 0 < t)
    (hh : min (M^(-α)) (α/2*t) ≤ y^(-α)) :
    y ≤ max M ((α/2*t)^(-α⁻¹)) := by
  rcases min_le_iff.mp hh with he | he
  · exact le_max_of_le_left ((Real.rpow_le_rpow_iff_of_neg hm hy (neg_neg_of_pos ha)).mp he)
  refine le_max_of_le_right
    ((Real.rpow_le_rpow_iff_of_neg (by positivity) hy (neg_neg_of_pos ha)).mp ?_)
  rwa [← Real.rpow_mul (by positivity : 0 ≤ α/2*t),neg_mul_neg,inv_mul_cancel₀ ha.ne',
    Real.rpow_one]

theorem lower_moment (hf : LogSlice f c C a A L) (hi : 0 < i)
    (hh : moment i f ≤ B) (hn : n ≤ i) :
    Expected volume (Relaxation.weight n f) B := by
  have he : Expected volume (Relaxation.weight i f) B := ⟨weight_int hf hi,hh⟩
  have hf' := hf.continuous.measurable
  refine he.mono (by unfold Relaxation.weight bracket; fun_prop) (weight_nonneg hf.density n) ?_
  exact fun v => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) hn)
    (hf.density.pos _).le

theorem ceiling (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀)) (hq : P*(3+γ) < 3)
    (hk : 0 < k₀) (hk' : 3*k₀ < P) (hw : exponent γ P < ν₀*k₀) :
    ∃ n : ℕ, ∀ X ≥ (1:ℝ), ∀ N₀ : ℝ, ∃ M > (0:ℝ),
      ∀ ⦃T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄, LogSolution b γ u T c C a A L →
        moment (2*(n+6)) (u 0) ≤ N₀ → (∀ t ∈ Icc 0 T, Decay (u t) P X) →
        ∀ t ∈ Ioc 0 T, ∀ v, u t v ≤ max M ((ν₀*k₀/2*t)^(-(ν₀*k₀)⁻¹)) := by
  obtain ⟨n,hn⟩ := threshold hγ hb hc hp hq hk hk' hw
  obtain ⟨_,h⟩ := ThermalTail.range hγ hb hc hp hq
  refine ⟨n,fun X hX N₀ => ?_⟩
  obtain ⟨J,hJ,hj⟩ := Uniform.from_cubic hγ n (cube P X) N₀
  obtain ⟨M,hM,hm⟩ := hn X hX (|N₀|+J) (by positivity)
  refine ⟨M,hM,?_⟩
  intro T c C a A L u hu hN hd t ht v
  have he := (Uniform.moment_le hu.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans hN
  have hj' := hj hb.folded ⟨le_rfl,hγ.2⟩ hu he (fun r hr =>
    cubic (density (hu.slice _ hr)) h.high (hd r hr) (one_pos.trans_le hX))
  have hα := mul_pos hb.exponent.1 hk
  refine invert ((hu.slice _ (Ioc_subset_Icc_self ht)).density.pos v) hM hα ht.1
    (inverse (restrict_solution hu (Ioc_subset_Icc_self ht)) hb.folded hγ hα hM ht.1 ?_ v)
  intro r hr
  have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
  have hz := (hj' _ hr').trans (add_le_add_right (hN.trans (le_abs_self _)) _)
  exact hm (hu.slice _ hr') (hd _ hr')
    (lower_moment (hu.slice _ hr') (by omega) hz (by omega))
    (lower_moment (hu.slice _ hr') (by omega) hz (by omega))

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity
