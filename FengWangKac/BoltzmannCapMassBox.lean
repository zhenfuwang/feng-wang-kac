import FengWangKac.BoltzmannCapMassIntegral

/-! # Velocity localization on a single relative speed band -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

variable {U₁ U₂ : Set Pair} {V : Set Velocity}

theorem drift_add (hi : Integrable (test f x r) (full b γ).law)
    (hu : MeasurableSet U₂) (hd : Disjoint U₁ U₂) :
    drift b γ f x r (U₁ ∪ U₂) = drift b γ f x r U₁ + drift b γ f x r U₂ :=
  setIntegral_union hd hu (secondary_int hi).integrableOn (secondary_int hi).integrableOn

theorem box_bound (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ)
    (hr : 0 < r) (hd : 0 < d) (hu : MeasurableSet U₁) (hv : MeasurableSet V)
    (hh : ∀ p ∈ U₁, tested b γ (cap r) f x p ≠ 0 →
      d ≤ speed p ∧ p.1 ∈ V ∧ p.2 ∈ V) :
    |drift b γ f x r U₁| ≤ (d^(γ+1)/r * G)*(∫ v in V, f v)^2 := by
  let H := V.indicator f
  have hh' (v) : 0 ≤ H v := indicator_nonneg (fun z _ => hf.nonneg z) v
  have hi' : Integrable H := hf.integrable.indicator hv
  let K := d^(γ+1)/r * G
  have hG : 0 ≤ G := zero_le_one.trans hb.size
  have hK : 0 ≤ K := by unfold K; positivity
  have he : (∫ p : Pair, K*(H p.1 * H p.2)) = K*(∫ v in V, f v)^2 := by
    rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul,← integral_indicator hv,sq]
  rw [drift,← integral_indicator hu,← he]
  refine abs_integral_le_integral_abs.trans (integral_mono ((secondary_int hi).indicator hu).abs
    ((hi'.mul_prod hi').const_mul K) fun p => ?_)
  have h0 := mul_nonneg hK (mul_nonneg (hh' p.1) (hh' p.2))
  by_cases hp : p ∈ U₁
  · rw [indicator_of_mem hp]
    by_cases h : tested b γ (cap r) f x p = 0
    · rw [h,abs_zero]
      exact h0
    obtain ⟨hs,h₁,h₂⟩ := hh p hp h
    have hw : |effect b γ (cap r) x p| ≤ K := by
      refine abs_integral_le_integral_abs.trans
        ((hb.action_expected (probe_cap hr) γ x p).le.trans ?_)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hd hs (by linarith [hγ.2])) hr.le) hG
    rw [tested,product,abs_mul,abs_of_nonneg (mul_nonneg (hf.nonneg _) (hf.nonneg _)),
      show H p.1 = f p.1 from indicator_of_mem h₁ _,
      show H p.2 = f p.2 from indicator_of_mem h₂ _,mul_comm K]
    exact mul_le_mul_of_nonneg_left hw (mul_nonneg (hf.nonneg _) (hf.nonneg _))
  rw [indicator_of_notMem hp,abs_zero]
  exact h0

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
