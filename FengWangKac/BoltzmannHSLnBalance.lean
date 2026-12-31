import FengWangKac.BoltzmannHSLnLower

/-! # Passage of the entropy dissipation inequality to the limit on every interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



theorem regular_balance (hu : LogSolution b γ u t c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hs : 0 ≤ s) (hst : s ≤ t) :
    AEMeasurable (fun r => production b γ (u r)) (volume.restrict (Ioc s t)) ∧
    (∫⁻ r in Ioc s t, production b γ (u r)) =
      ENNReal.ofReal (boltzmannEntropy (u s) - boltzmannEntropy (u t)) := by
  obtain ⟨hi,he⟩ := entropy_balance hu hb hγ (right_mem_Icc.mpr (hs.trans hst))
  obtain ⟨hj,hf⟩ := entropy_balance hu hb hγ (show s ∈ Icc 0 t from ⟨hs,hst⟩)
  have hk := hj.symm.trans hi
  have hl := intervalIntegral.integral_add_adjacent_intervals hj hk
  have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hk
  have ha : (fun r => production b γ (u r)) =ᵐ[volume.restrict (Ioc s t)]
      (fun r => ENNReal.ofReal (dissipationRate b γ (u r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact production_eq (hu.slice r ⟨hs.trans hr.1.le,hr.2⟩) hb hγ
  refine ⟨(hm.aestronglyMeasurable.aemeasurable.ennreal_ofReal).congr ha.symm,?_⟩
  have hq : boltzmannEntropy (u s) - boltzmannEntropy (u t) =
      ∫ r in s..t, dissipationRate b γ (u r) := by linarith only [he,hf,hl]
  rw [hq,intervalIntegral.integral_of_le hst,lintegral_congr_ae ha,
    ofReal_integral_eq_lintegral_ofReal hm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact rate_nonneg (hu.slice r ⟨hs.trans hr.1.le,hr.2⟩).density b γ

namespace Scheme.Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem dissipation (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ r in Ioc s t, production b γ (u r)) ≤
      ENNReal.ofReal (boltzmannEntropy (u s) - boltzmannEntropy (u t)) := by
  have ht := hs.trans hst
  have hi (n : ℕ) : AEMeasurable (fun r =>
      production (S.law (φ n)) (exponent γ (φ n)) (S.path (φ n) r))
      (volume.restrict (Ioc s t)) ∧
      (∫⁻ r in Ioc s t, production (S.law (φ n)) (exponent γ (φ n)) (S.path (φ n) r)) =
        ENNReal.ofReal (boltzmannEntropy (S.path (φ n) s) - boltzmannEntropy (S.path (φ n) t)) := by
    obtain ⟨_,_,_,_,_,hu⟩ := S.regular (φ n) t ht
    exact regular_balance hu (S.first_law _).folded (S.kinetic _) hs hst
  have hl := (ENNReal.continuous_ofReal.tendsto _).comp
    ((h.boltzmann hs).2.sub (h.boltzmann ht).2)
  rw [← hl.liminf_eq]
  have hh := lintegral_liminf_le' (fun n => (hi n).1)
  simp_rw [fun n => (hi n).2] at hh
  refine le_trans (lintegral_mono_ae ?_) hh
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact h.production_lower (hs.trans hr.1.le)

theorem boltzmann_antitone :
    AntitoneOn (fun t => boltzmannEntropy (u t)) (Ici 0) := by
  intro s hs t ht hst
  refine le_of_tendsto_of_tendsto (h.boltzmann ht).2 (h.boltzmann hs).2
    (Eventually.of_forall (fun n => ?_))
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular (φ n) t ht
  have ha := Damping.entropy_antitone hu (S.first_law _).folded (S.kinetic _)
    (by norm_num : (0:ℝ) < 1) 0 (show s ∈ Icc 0 t from ⟨hs,hst⟩) (right_mem_Icc.mpr ht) hst
  simp only [Damping.thermal_balance hu (S.first_law _).folded (S.kinetic _)
    (by norm_num : (0:ℝ) < 1) 0 (show s ∈ Icc 0 t from ⟨hs,hst⟩),
    Damping.thermal_balance hu (S.first_law _).folded (S.kinetic _)
      (by norm_num : (0:ℝ) < 1) 0 (show t ∈ Icc 0 t from right_mem_Icc.mpr ht),
    sub_le_sub_iff_right] at ha
  exact ha

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
