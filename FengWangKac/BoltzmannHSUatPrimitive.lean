import FengWangKac.BoltzmannHSUatContinuous

/-! # A mixed fundamental theorem from continuous responses -/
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
theorem integral_distance (h₁ : ContinuousOn Φ₁ (Ici 0)) (h₂ : ContinuousOn Φ₂ (Ici 0))
    (ht : 0 ≤ t) (he : ∀ x ∈ Icc 0 t, ‖Φ₁ x - Φ₂ x‖ ≤ ε) :
    ‖primitive Φ₁ t - primitive Φ₂ t‖ ≤ ε * t := by
  have hi : IntervalIntegrable Φ₁ volume 0 t :=
    (h₁.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hj : IntervalIntegrable Φ₂ volume 0 t :=
    (h₂.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [primitive,primitive,← intervalIntegral.integral_sub hi hj]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq
    (by rw [sub_zero,abs_of_nonneg ht])
  rw [uIoc_of_le ht]
  exact fun x hx => he x ⟨hx.1.le,hx.2⟩

theorem distance_limit {X : ℕ → ℝ} (h : ∀ n, ‖X n - x‖ ≤ fraction n * C) :
    Tendsto X atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) h
    (by simpa only [zero_mul] using fraction_limit.mul_const C)

theorem Mixture.poly_balance (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (ht : 0 ≤ t) (p : Polynomial ℝ) :
    average (A₀.mix t) ψ (primitive (fun x => p.eval x)) -
      average (A₀.mix 0) ψ (primitive (fun x => p.eval x)) =
    primitive (fun s => response (A₀.mix s) ψ (full b γ) (fun x => p.eval x)) t := by
  have hc := A₀.continuous_average hp (primitive_continuous p.continuous)
  have hd := A₀.poly_response hp p
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (hc.mono Icc_subset_Ici_self)
    (fun r hr => (A₀.poly_primitive hp hr.1.le p).mono
      (fun _ hs => hr.1.le.trans (le_of_lt hs)))
    ((hd.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)).symm

theorem Mixture.primitive_balance (A₀ : Mixture b γ f I U₀) (hp : SmoothProbe ψ K M)
    (ht : 0 ≤ t) (h : Continuous Q) :
    average (A₀.mix t) ψ (primitive Q) - average (A₀.mix 0) ψ (primitive Q) =
    primitive (fun s => response (A₀.mix s) ψ (full b γ) Q) t := by
  obtain ⟨p,he⟩ := polynomial_approximation h M
  have hu (s : ℝ) : Tendsto (fun n => average (A₀.mix s) ψ
      (primitive (fun x => (p n).eval x))) atTop (𝓝 (average (A₀.mix s) ψ (primitive Q))) := by
    refine distance_limit (C := M) fun n =>
      hp.average_diff (A₀.mix s) (primitive_continuous (p n).continuous)
        (primitive_continuous h) (fun x hx => ?_)
    exact (integral_distance (p n).continuous.continuousOn h.continuousOn hx.1
      (fun y hy => he n y ⟨hy.1,hy.2.trans hx.2⟩)).trans
      (mul_le_mul_of_nonneg_left hx.2 (fraction_range _).1.le)
  have hv : Tendsto (fun n => primitive (fun s => response (A₀.mix s) ψ (full b γ)
      (fun x => (p n).eval x)) t) atTop
      (𝓝 (primitive (fun s => response (A₀.mix s) ψ (full b γ) Q) t)) := by
    refine distance_limit (C := cost b K I*t) fun n => ?_
    rw [← mul_assoc]
    exact integral_distance (A₀.poly_response hp (p n)) (A₀.continuous_response hp h) ht
      (fun s _ => hp.response_diff (A₀.mix s) A₀.moment A₀.soft (p n).continuous h
        (fraction_range n).1.le (he n))
  exact tendsto_nhds_unique (((hu t).sub (hu 0)).congr fun n =>
    A₀.poly_balance hp ht (p n)) hv

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
