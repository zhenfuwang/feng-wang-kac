import FengWangKac.BoltzmannHSUlDimension
import FengWangKac.BoltzmannHSEoScheme

/-! # Dimension bound for exceptional times in regular approximations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
open scoped NNReal
open Viscosity

theorem dimension_ratio {d : ℝ≥0∞} (H : Balance γ ν₀ σ k)
    (h : ∀ p q : ℝ, σ*k < p → p < q → q < ν₀*k → d ≤ ENNReal.ofReal (p/q)) :
    d ≤ ENNReal.ofReal (σ/ν₀) := by
  have hi : 0 < ν₀*k := mul_pos H.angle.1 H.exponent
  have hh (p : ℝ) (hp : σ*k < p) (hu : p < ν₀*k) :
      d ≤ ENNReal.ofReal (p/(ν₀*k)) := by
    have ht : Tendsto (fun q => p/q) (𝓝[<] (ν₀*k)) (𝓝 (p/(ν₀*k))) :=
      tendsto_const_nhds.div nhdsWithin_le_nhds hi.ne'
    refine ge_of_tendsto (ENNReal.tendsto_ofReal ht) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds hu)] with q hq hq'
    exact h p q hp hq' hq
  have ht : Tendsto (fun p => p/(ν₀*k)) (𝓝[>] (σ*k)) (𝓝 (σ*k/(ν₀*k))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.div_const _)
  rw [mul_div_mul_right _ _ H.exponent.ne'] at ht
  refine ge_of_tendsto (ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds H.ratio)] with p hp hp'
  exact hh p hp hp'

theorem scheme_dimension (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (S : Viscosity.Scheme b γ f) (φ : ℕ → ℕ) :
    dimH {t | 0 < t ∧ Burst (S.path ∘ φ) t} ≤ ENNReal.ofReal (σ/ν₀) := by
  refine dimension_ratio H ?_
  intro p q hp hq hu
  have hp' := (mul_pos H.positive H.exponent).trans hp
  obtain ⟨G,hG,M,hM,hd⟩ := scheme_drift H hp hq hu hb S
  have hM' := one_pos.trans_le hM
  have hc (n : ℕ) : ∃ J, Charge (S.path (φ n)) J (p/q) p (p*G/(min (p/2) 1)) (M^(-q))
      (2*Fisher.information f) := by
    obtain ⟨_,_,_,_,hb',_⟩ := S.angular (φ n)
    have hh := charge (S.regular (φ n)) hb' (S.kinetic (φ n)) (S.gap (φ n))
      (Viscosity.Scheme.square γ _) hp' hq hM' hG (hd _)
    rw [S.initial] at hh
    exact hh
  choose J hJ using hc
  exact burst_dimension hp' (div_nonneg hp'.le (hp'.trans hq).le)
    (Real.rpow_pos_of_pos hM' _) hJ

theorem null_of_dimension (H : Balance γ ν₀ σ k)
    (h : dimH E ≤ ENNReal.ofReal (σ/ν₀)) : volume E = 0 := by
  have hx : ENNReal.ofReal (σ/ν₀) < 1 :=
    ENNReal.ofReal_lt_one.mpr ((div_lt_one H.angle.1).mpr H.gap)
  have hl := hausdorffMeasure_of_dimH_lt (d := 1) (h.trans_lt (by simpa using hx))
  simpa [hausdorffMeasure_real] using hl

theorem scheme_null (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (S : Viscosity.Scheme b γ f) (φ : ℕ → ℕ) :
    volume {t | 0 < t ∧ Burst (S.path ∘ φ) t} = 0 :=
  null_of_dimension H (scheme_dimension H hb S φ)

end FengWangKac.Boltzmann.Continuation.Partial
