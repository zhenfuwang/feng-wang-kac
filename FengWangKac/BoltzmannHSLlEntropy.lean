import FengWangKac.BoltzmannHSLlContact
import FengWangKac.BoltzmannLongRelaxation
import FengWangKac.BoltzmannLongInvariants
import FengWangKac.BoltzmannLongBalance
import FengWangKac.BoltzmannLongMoments

/-! # Relative entropy is nonincreasing along stopped paths for any fixed thermal state -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Damping
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


theorem thermal_balance (hu : LogSolution b γ u τ c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hT : 0 < T) (w : Velocity)
    (ht : t ∈ Icc 0 τ) :
    velocityEntropy (u t) (thermal T w) = boltzmannEntropy (u t) -
      (∫ v, log (thermal T w v) * u 0 v) := by
  have hm := LongTime.moments hu hb hγ ht
  have hf := hu.slice t ht
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hT w
  have he : (∫ v, log (thermal T w v) * u t v) = ∫ v, log (thermal T w v) * u 0 v := by
    rw [log_thermal_mean hT w hf.density hf.bounds,
      log_thermal_mean hT w hu.initial.density hu.initial.bounds,hm.mass,hm.energy,hm.momentum]
  rw [boltzmannEntropy,← he,
    ← integral_sub (log_cross hf.density hf.bounds hf.density hf.bounds)
      (log_cross hf.density hf.bounds hg.density hg.bounds)]
  apply integral_congr_ae
  filter_upwards with v
  rw [log_div (hf.density.pos v).ne' (hg.density.pos v).ne']
  ring

theorem entropy_antitone (hu : LogSolution b γ u τ c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hT : 0 < T) (w : Velocity) :
    AntitoneOn (fun t => velocityEntropy (u t) (thermal T w)) (Icc 0 τ) := by
  intro s hs t ht hst
  dsimp only
  rw [thermal_balance hu hb hγ hT w ht,thermal_balance hu hb hγ hT w hs]
  apply sub_le_sub_right
  obtain ⟨hi,he⟩ := entropy_balance hu hb hγ ht
  have hh := intervalIntegral.integral_mono_interval le_rfl hs.1 hst (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact rate_nonneg (hu.slice r ⟨hr.1.le,hr.2.trans ht.2⟩).density b γ) hi
  linarith only [hh,he,(entropy_balance hu hb hγ hs).2]

theorem remain_near (hu : LogSolution b γ u τ c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hT : 0 < T) (hδ : 0 < δ) (hs : s ∈ Icc 0 τ)
    (he : velocityEntropy (u s) (thermal T w) ≤ δ^2/2) (ht : t ∈ Icc s τ) :
    velocityL1 (u t) (thermal T w) ≤ δ := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hT w
  have ht' : t ∈ Icc 0 τ := ⟨hs.1.trans ht.1,ht.2⟩
  refine (pinsker (hu.slice t ht') hg).trans ((Real.sqrt_le_iff).mpr ⟨hδ.le,?_⟩)
  linarith only [(entropy_antitone hu hb hγ hT w hs ht' ht.1).trans he]

end Continuation.Damping
end FengWangKac.Boltzmann
