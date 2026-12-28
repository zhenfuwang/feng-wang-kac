import FengWangKac.KacProcessLinear

/-! # Uniqueness for finite laws, including events of probability zero -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g h φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}

namespace Curve

theorem bounded (h : Curve W F) : EnergyLocallyBounded F := by
  intro S
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S)).exists_bound_of_continuousOn
    W.smooth.continuous.continuousOn
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun t ht => ?_⟩
  filter_upwards [(h.packet t ht).bound] with V hv hs
  have he : energy V ∈ Icc 0 S := ⟨(Nat.cast_nonneg N).trans (energy_ge_count V),hs⟩
  exact hv.trans ((le_abs_self _).trans ((hB _ he).trans (le_max_right _ _)))

theorem unique (h : Curve W F) (k : Curve R G) (hn : 0 < N)
    (he : F 0 =ᵐ[volume] G 0) (ht : 0 ≤ t) : F t =ᵐ[volume] G t := by
  have hm := integral_congr_ae he
  rcases (integral_nonneg_of_ae (h.packet 0 le_rfl).pos).eq_or_lt with hz|hp
  · exact ((h.packet t ht).zero ((h.mass ht).trans hz.symm)).trans
      ((k.packet t ht).zero ((k.mass ht).trans (hm.symm.trans hz.symm))).symm
  have hh := h.smul (inv_pos.mpr hp)
  have hk := k.smul (inv_pos.mpr hp)
  have hi := hh.weak (by rw [integral_const_mul,inv_mul_cancel₀ hp.ne'])
  have hj := hk.weak (by rw [integral_const_mul,← hm,inv_mul_cancel₀ hp.ne'])
  have hs := hh.bounded.unique hk.bounded hn hi hj
    (he.mono fun V hv => congrArg ((∫ x, F 0 x)⁻¹ * ·) hv) t ht
  exact hs.mono fun V hv => mul_left_cancel₀ (inv_ne_zero hp.ne') hv

end Curve

end FengWangKac.KacProcess
