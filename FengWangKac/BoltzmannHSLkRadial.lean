import FengWangKac.BoltzmannHSLkRecoil

/-! # Uniform radial estimates on compact intervals of soft exponents -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


/-- Soft exponents in a compact interval allow an arbitrarily small
coefficient at the more singular auxiliary exponent α. -/
theorem split_power (ha : α < a) (haa : a ≤ -2) (hη : 0 < η) (hL : 0 < L) :
    ∃ K ≥ (1 : ℝ), ∀ γ ∈ Icc a (-2), ∀ r ≥ 0,
      L * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K := by
  have hq := (Real.continuousAt_rpow_const 0 (a - α)
    (Or.inr (sub_nonneg.mpr ha.le))).tendsto
  rw [Real.zero_rpow (sub_pos.mpr ha).ne'] at hq
  have hz : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ₁,hδ₂⟩ := (hz.and
    (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      ((hq.eventually (gt_mem_nhds (div_pos hη hL))).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < δ at hδ
  change δ ^ (a - α) < η / L at hδ₂
  let K := 1 + L * δ ^ (a + 2)
  have hδ₃ : 1 ≤ δ ^ (a + 2) := by
    simpa using Real.rpow_le_rpow_of_nonpos hδ hδ₁.le (show a + 2 ≤ 0 by linarith)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K, hK, ?_⟩
  intro γ hγ r hr
  have hη' := mul_nonneg hη.le (Real.rpow_nonneg hr (α + 2))
  have h₁ : L * r ^ (γ + 2) ≤ K → L * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K :=
    fun h => le_add_of_nonneg_of_le hη' h
  have h₂ : L ≤ K := by
    linarith only [le_mul_of_one_le_right hL.le hδ₃, show K = 1 + L * δ ^ (a + 2) from rfl]
  rcases hr.eq_or_lt with he | hr
  · apply h₁
    rw [← he]
    by_cases hh : γ + 2 = 0
    · simpa [hh] using h₂
    rw [Real.zero_rpow hh, mul_zero]
    exact zero_le_one.trans hK
  rcases le_total 1 r with he | he
  · exact h₁ ((mul_le_of_le_one_right hL.le
      (Real.rpow_le_one_of_one_le_of_nonpos he (by linarith only [hγ.2]))).trans h₂)
  rcases le_total δ r with hd | hd
  · have h₃ := (Real.rpow_le_rpow_of_exponent_ge hr he (add_le_add_right hγ.1 2)).trans
      (Real.rpow_le_rpow_of_nonpos hδ hd (by linarith only [hγ.1, hγ.2] : a + 2 ≤ 0))
    exact h₁ ((mul_le_mul_of_nonneg_left h₃ hL.le).trans
      (le_add_of_nonneg_left zero_le_one))
  have hm := (Real.rpow_le_rpow_of_exponent_ge hr he
    (show a - α ≤ γ - α by linarith only [hγ.1])).trans
      (Real.rpow_le_rpow hr.le hd (sub_nonneg.mpr ha.le))
  have hh := ((le_div_iff₀ hL).mp (hm.trans hδ₂.le))
  have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hr.le (α + 2))
  refine le_add_of_le_of_nonneg ?_ (zero_le_one.trans hK)
  rw [show γ + 2 = (γ - α) + (α + 2) by ring, Real.rpow_add hr]
  linarith only [hh']

theorem cancel_power (γ : ℝ) (hr : 0 ≤ r) :
    r ^ γ * r ^ 2 ≤ r ^ (γ + 2) := by
  rcases hr.eq_or_lt with he | hr
  · rw [← he, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact Real.rpow_nonneg le_rfl _
  rw [Real.rpow_add hr, Real.rpow_two]

theorem compensation_lower (hγ : VerySoft γ) (h : Relaxation.Order p X Y)
    (hxy : 2 * Y ≤ X) : 1 ≤ 18 * X ^ 3 * speed p ^ γ := by
  have hp : 0 < speed p := by
    refine (speed_nonneg p).lt_of_ne fun he => ?_
    have he' := sub_eq_zero.mp (norm_eq_zero.mp (show ‖p.1 - p.2‖ = 0 from he.symm))
    have heq : X = Y := by
      rcases h.coords with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [he']
    linarith only [heq, h.small, hxy]
  have hc : compensation p ≤ 18 * X ^ 3 := by
    linarith only [h.comp_bound, pow_le_pow_left₀ h.small.le h.le 3]
  exact (comp_lower hγ hp).trans
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hp.le _))

end Continuation.Uniform
end FengWangKac.Boltzmann
