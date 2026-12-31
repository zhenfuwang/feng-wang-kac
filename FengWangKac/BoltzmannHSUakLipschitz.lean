import FengWangKac.BoltzmannHSUakEstimate

/-! # Lipschitz continuity at the attained endpoint -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

open Fisher.LocalCap

open scoped NNReal

theorem norm_point [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 0 < p) (h : Integrable f) (hi : Expected volume (fun v => |f v|^p) K) :
    ‖point p f‖ ≤ K ^ p⁻¹ := by
  have hz := ENNReal.ofReal_pos.mpr hp
  have hm : MemLp f (ENNReal.ofReal p) := by
    rw [← integrable_norm_rpow_iff h.aestronglyMeasurable hz.ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    simpa only [Real.norm_eq_abs] using hi.integrable
  rw [Lp.norm_def,eLpNorm_congr_ae (ae_point hm),
    hm.eLpNorm_eq_integral_rpow_norm hz.ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)]
  simp only [Real.norm_eq_abs]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hi.le (by positivity)

theorem secant_lipschitz [Fact (1 ≤ ENNReal.ofReal p)] (H : S.Limit φ u)
    (hp : 1 ≤ p) (hu : p ≤ 3)
    (h : ∀ t, 0 ≤ t → Expected volume (fun v => |flux b γ (u t) v| ^ p) K) :
    LipschitzOnWith (Real.toNNReal (K ^ p⁻¹)) (fun r => point p (u r)) (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul (fun s hs t ht => ?_)
  by_cases he : t = s
  · simp [he]
  have hb := secant_power H hs ht hp h he
  have hn := norm_point (by linarith : 0 < p) (secant_int H hs ht) hb
  rw [← point_slope H hs ht hp hu,slope_def_module,norm_smul,norm_inv] at hn
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))] at hn
  rw [dist_comm,dist_eq_norm,dist_comm,dist_eq_norm,mul_comm]
  exact hn.trans (mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal _) (norm_nonneg _))

theorem endpoint_range (hγ : VerySoft γ) : 3/(-1-γ) ∈ Icc (1:ℝ) 3 := by
  have hm : 0 < -1-γ := by linarith [hγ.2]
  exact ⟨(le_div_iff₀ hm).mpr (by linarith [hγ.1]),
    (div_le_iff₀ hm).mpr (by linarith [hγ.2])⟩

theorem endpoint_lipschitz (H : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    let p := 3/(-1-γ)
    letI := normed (endpoint_range S.soft).1
    (∀ t, 0 ≤ t → MemLp (u t) (ENNReal.ofReal p) ∧ MemLp (flux b γ (u t)) (ENNReal.ofReal p)) ∧
    ∃ K : ℝ≥0, LipschitzOnWith K (fun r => point p (u r)) (Ici 0) := by
  letI := normed (endpoint_range S.soft).1
  obtain ⟨hp,hu⟩ := endpoint_range S.soft
  have he t ht := endpoint H (t := t) ht hb hc
  exact ⟨fun t ht => ⟨density_class H ht hp hu,
    lp_class hp le_rfl (flux_integrable (H.difference_integrable ht)) (he t ht).integrable⟩,
    ⟨_,secant_lipschitz H hp hu he⟩⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
