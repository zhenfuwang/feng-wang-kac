import FengWangKac.BoltzmannHSUbaBall

/-! # Strong convergence of the smoothing kernels on signed integrable data -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}

theorem Smoothing.mass_preserving (hg : Smoothing g K 1) (hm : Measurable f)
    (hi : Integrable f) : (∫ y, spread g f y) = ∫ v, f v := by
  have h := hg.transfer (ϕ := fun _ => 1)
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩ hm hi
  simpa only [pull,one_mul,sub_eq_add_neg,integral_add_right_eq_self,hg.mass] using h.symm

theorem Smoothing.contraction (hg : Smoothing g K 1) (hm : Measurable f)
    (hi : Integrable f) : (∫ y, |spread g f y|) ≤ ∫ v, |f v| := by
  refine (integral_mono (hg.spread_int hm hi).abs (hg.spread_int hm.abs hi.abs)
    (fun v => ?_)).trans_eq (hg.mass_preserving hm.abs hi.abs)
  unfold spread
  refine abs_integral_le_integral_abs.trans_eq ?_
  simp only [abs_mul,abs_of_nonneg (hg.range _).1]

theorem Smoothing.loss_l1 (hg : Smoothing g K 1) (hm : Measurable f)
    (hi : Integrable f) : spreadError g f ≤ 2 * ∫ v, |f v| := by
  have hs := hg.spread_int hm hi
  refine (integral_mono (hs.sub' hi).abs (hs.abs.add'' hi.abs)
    (fun v => abs_sub _ _)).trans ?_
  rw [integral_add hs.abs hi.abs,two_mul]
  exact add_le_add_right (hg.contraction hm hi) _

theorem signed_limit (hi : Integrable f)
    (hj : ∀ n, Integrable (seq n))
    (hb : ∀ n, (∫ v, |seq n v|) ≤ ∫ v, |f v|)
    (ht : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => velocityL1 (seq n) f) atTop (𝓝 0) := by
  let A (n : ℕ) (v : Velocity) := |seq n v - f v| + |f v| - |seq n v|
  have ha (n) : Integrable (A n) :=
    (((hj n).sub' hi).abs.add'' hi.abs).sub' (hj n).abs
  have hd : Tendsto (fun n => ∫ v, A n v) atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure Velocity)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _ (fun n => (ha n).aestronglyMeasurable)
      (hi.abs.const_mul 2) (fun n => ae_of_all _ fun v => ?_) ?_
    · have h₁ := abs_sub (seq n v) (f v)
      have h₂ := abs_sub_abs_le_abs_sub (seq n v) (f v)
      unfold A
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [abs_nonneg (f v)],by linarith⟩
    filter_upwards [ht] with v hv
    simpa only [A,sub_self,abs_zero,zero_add] using
      (((hv.sub_const (f v)).abs.add_const |f v|).sub hv.abs)
  refine squeeze_zero (fun _ => velocityL1_nonneg _ _) (fun n => ?_) hd
  unfold A
  rw [integral_sub (((hj n).sub' hi).abs.add'' hi.abs) (hj n).abs,
    integral_add ((hj n).sub' hi).abs hi.abs,velocityL1]
  linarith only [hb n]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
