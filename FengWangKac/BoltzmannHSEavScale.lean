import FengWangKac.BoltzmannHSEauContact

/-! # Power limits and scale separation for the endpoint argument -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

theorem small_rpow (hα : 0 < α) : Tendsto (fun r : ℝ => r^α) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.zero_rpow hα.ne'] using
    (Real.continuous_rpow_const hα.le).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))

theorem small_cost (hα : 0 < α) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), C*r^α ≤ ε := by
  have ht := (small_rpow hα).const_mul C
  rw [mul_zero] at ht
  exact ht.eventually (ge_mem_nhds hε)

theorem large_cost (hα : 0 < α) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ K in atTop, C*K^(-α) ≤ ε := by
  have ht := (tendsto_rpow_neg_atTop hα).const_mul C
  rw [mul_zero] at ht
  exact ht.eventually (ge_mem_nhds hε)

theorem eventually_short (hα : 0 < α) (ht : 0 < t) (C : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ t-C*r^α :=
  (small_cost hα ht C).mono fun _ => sub_nonneg.mpr

theorem shift_left (hα : 0 < α) (hC : 0 < C) (t : ℝ) :
    Tendsto (fun r : ℝ => t-C*r^α) (𝓝[>] 0) (𝓝[<] t) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((small_rpow hα).const_mul C).const_sub t
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact sub_lt_self _ (mul_pos hC (Real.rpow_pos_of_pos (mem_Ioi.mp hr) _))

theorem eventually_separated (hK : 1 ≤ K) (hA : 4*K ≤ A) (hL : 16*A ≤ L) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Separation K A L r := by
  filter_upwards [self_mem_nhdsWithin,
    small_cost (by norm_num : 0 < (1:ℝ)/2) zero_lt_one (32*L),
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num : (0:ℝ) < 1))] with r hr ha hb
  have hr' := mem_Ioi.mp hr
  rw [← Real.sqrt_eq_rpow] at ha
  refine ⟨hK,hA,hL,?_,Real.sqrt_le_one.mpr hb,hr'⟩
  have he := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg r)
  rwa [mul_assoc,Real.mul_self_sqrt hr'.le,one_mul] at he

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
