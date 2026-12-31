import FengWangKac.BoltzmannHSEbzHalf

/-! # Sharp angular moment on a grazing sector for Hölder inputs -/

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


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
theorem angular_integral (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : ν₀ < δ) (hs : 0 < s) (hu : s ≤ 1) :
    (∫ t in Ioc (0:ℝ) s, β t * t^δ) ≤ D/(δ-ν₀) * s^(δ-ν₀) := by
  have h₁ : -1 < -1-ν₀+δ := by linarith
  have hi : IntegrableOn (fun t : ℝ => t^(-1-ν₀+δ)) (Ioc 0 s) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hs).mpr h₁
  have he : Ioc 0 s ⊆ Ioc 0 (π/2) := Ioc_subset_Ioc le_rfl (by linarith [two_le_pi])
  refine (integral_mono_of_nonneg ?_ (hi.const_mul D) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg ((mul_nonneg hb.lower_pos.le
      (Real.rpow_nonneg ht.1.le _)).trans (hb.lower t (he ht))) (Real.rpow_nonneg ht.1.le _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.rpow_add ht.1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb.upper _ (he ht)) (Real.rpow_nonneg ht.1.le _)
  rw [integral_const_mul,← intervalIntegral.integral_of_le hs.le,integral_rpow (Or.inl h₁),
    show -1-ν₀+δ+1 = δ-ν₀ by ring,Real.zero_rpow (sub_pos.mpr hd).ne']
  ring

theorem brief_moment (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : ν₀ < δ) (hs : 0 < s) (hu : s ≤ 1) (e : Direction) :
    Expected surface (fun σ => brief b e s σ * (bend e σ)^δ)
      (D/(δ-ν₀) * s^(δ-ν₀)) := by
  have hi := hb.power_integrable hd e
  refine ⟨hi.mono' ((brief_meas _ _ _).mul ((bend_meas _).pow_const _)).aestronglyMeasurable
    (ae_of_all _ fun σ => ?_),?_⟩
  · have hh := Real.rpow_nonneg (bend_nn e σ) δ
    rw [Real.norm_of_nonneg (mul_nonneg (brief_nn _ _ _ _) hh)]
    exact mul_le_mul_of_nonneg_right (brief_le _ _ _ _) hh
  let E := Ioc (0:ℝ) s
  let q := E.indicator (fun t => t^δ)
  have hq : Measurable q := (measurable_id.pow_const δ).indicator measurableSet_Ioc
  have he : E ⊆ Ioc 0 (π/2) := Ioc_subset_Ioc le_rfl (by linarith [two_le_pi])
  have h₀ (σ) : brief b e s σ * (bend e σ)^δ = b (dot e σ) * q (bend e σ) := by
    by_cases hz : b (dot e σ) = 0
    · simp [brief,hz]
    have hv := (bend_mem hb.folded hz).1
    by_cases ht : bend e σ ≤ s
    · rw [brief,if_pos ht,show q (bend e σ) = _ from indicator_of_mem
        (show bend e σ ∈ E from ⟨hv,ht⟩) _]
    rw [brief,if_neg ht,show q (bend e σ) = 0 from indicator_of_notMem
      (show bend e σ ∉ E from fun h => ht h.2) _,zero_mul,mul_zero]
  have h₁ : (fun t => β t*q t) = E.indicator (fun t => β t*t^δ) := by
    funext t
    by_cases ht : t ∈ E <;> simp [q,ht]
  simp_rw [h₀]
  rw [bend_formula hb e hq,h₁,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset he]
  exact angular_integral hb hd hs hu

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
