import FengWangKac.BoltzmannHSUajDerivative

/-! # Global Lipschitz and C¹ regularity in velocity Lp spaces -/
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

open scoped NNReal

theorem exponent_range (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hc : γ+ν₀ ≤ -2) : upperPower γ ν₀ ∈ Ioc (3/2:ℝ) 3 := by
  have hm : 0 < -1-γ := by linarith [hγ.2]
  rw [upperPower_eq hc]
  exact ⟨(lt_div_iff₀ hm).mpr (by linarith [hγ.1]),
    (div_le_iff₀ hm).mpr (by linarith [hb.exponent.1])⟩

theorem higher_bound (H : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hu : p < upperPower γ ν₀) :
    ∃ q > p, ∃ K > (0:ℝ), ∀ t, 0 ≤ t → Expected volume (fun v => |flux b γ (u t) v| ^ q) K := by
  obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hu (exponent_range hb S.soft hc).1)
  exact ⟨q,(max_lt_iff.mp hq).1,limit_exponent H hb (max_lt_iff.mp hq).2 hq'⟩

theorem velocity_bound [Fact (1 ≤ ENNReal.ofReal p)] (H : S.Limit φ u) (ht : 0 ≤ t)
    (hp : 1 ≤ p) (hpq : p < q) (h : Expected volume (fun v => |flux b γ (u t) v| ^ q) K) :
    ‖point p (flux b γ (u t))‖ ≤ (fluxPrice b γ f + K) ^ p⁻¹ := by
  have hi := flux_integrable (H.difference_integrable ht)
  have hm := lp_class hp hpq.le hi h.integrable
  have hp' : 0 < p := by linarith
  have hz := ENNReal.ofReal_pos.mpr hp'
  have he := hm.integrable_norm_rpow hz.ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp'.le] at he
  have hl : (∫ v, ‖flux b γ (u t) v‖ ^ p) ≤ fluxPrice b γ f + K := by
    refine (integral_mono he (hi.norm.add h.integrable) (fun v => ?_)).trans ?_
    · rw [Real.norm_eq_abs]
      exact lower_rpow hp hpq.le (abs_nonneg _)
    simp only [Pi.add_apply]
    rw [integral_add hi.norm h.integrable]
    exact add_le_add (H.flux_l1 ht) h.le
  rw [Lp.norm_def,eLpNorm_congr_ae (ae_point hm),
    hm.eLpNorm_eq_integral_rpow_norm hz.ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp'.le,ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _)]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hl (by positivity)

theorem normed (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩

theorem regularity (H : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hp : 1 ≤ p) (hu : p < 3/(-1-γ)) :
    letI := normed hp
    (∀ t, 0 ≤ t → MemLp (u t) (ENNReal.ofReal p) ∧ MemLp (flux b γ (u t)) (ENNReal.ofReal p)) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt (fun r => point p (u r))
      (point p (flux b γ (u t))) (Ici 0) t) ∧
    ContDiffOn ℝ 1 (fun r => point p (u r)) (Ici 0) ∧
    ∃ K : ℝ≥0, LipschitzOnWith K (fun r => point p (u r)) (Ici 0) := by
  letI := normed hp
  rw [← upperPower_eq hc] at hu
  obtain ⟨q,hq,K,_,hK⟩ := higher_bound H hb hc hu
  have hp₀ := hu.le.trans (exponent_range hb S.soft hc).2
  have hd (t) (ht : 0 ≤ t) := derivative_of_power H ht hp hp₀ hq hK
  refine ⟨fun t ht => ⟨density_class H ht hp hp₀,lp_class hp hq.le
    (flux_integrable (H.difference_integrable ht)) (hK _ ht).integrable⟩,hd,?_,?_⟩
  · rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_derivWithin
      (uniqueDiffOn_Ici _)]
    refine ⟨fun _ ht => (hd _ ht).differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    exact (continuous_of_power H hp hq hK).congr fun t ht =>
      (hd t ht).derivWithin (uniqueDiffOn_Ici _ t ht)
  refine ⟨Real.toNNReal ((fluxPrice b γ f + K) ^ p⁻¹),
    (convex_Ici (0:ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd (fun t ht => ?_)⟩
  exact_mod_cast (velocity_bound H ht hp hq (hK t ht)).trans (Real.le_coe_toNNReal _)

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
