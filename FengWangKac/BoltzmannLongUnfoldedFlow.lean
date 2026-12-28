import FengWangKac.BoltzmannLongPairWeak
import FengWangKac.BoltzmannLongLogMass

/-! # Both weak formulations and entropy balance for the unfolded collision law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem signed_time (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T) (hd : ContDiff ℝ 2 ψ)
    (hB : Curvature ψ B) :
    IntervalIntegrable (fun r => signedRate (unfolded b) γ (u r) ψ) volume 0 t ∧
    (∫ v, ψ v*u t v) - (∫ v, ψ v*u 0 v) =
      ∫ r in (0:ℝ)..t, signedRate (unfolded b) γ (u r) ψ := by
  obtain ⟨hi,he⟩ := (curvature_growth hd hB).equation hu hb hγ ht
  have hh : (fun r => signedRate (unfolded b) γ (u r) ψ) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun r => ∫ v, ψ v * softQ b γ (u r) v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (signed_formula (hu.slice r ⟨hr.1.le,hr.2.trans ht.2⟩) hb hγ hd hB).2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hi.congr hh.symm),?_⟩
  rw [he,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    integral_congr_ae hh]

theorem unfolded_balance (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T) :
    IntervalIntegrable (fun r => dissipationRate (unfolded b) γ (u r)) volume 0 t ∧
    boltzmannEntropy (u t) + (∫ r in (0:ℝ)..t, dissipationRate (unfolded b) γ (u r)) =
      boltzmannEntropy (u 0) := by
  obtain ⟨hi,he⟩ := entropy_balance hu hb hγ ht
  have hh : (fun r => dissipationRate (unfolded b) γ (u r)) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun r => dissipationRate b γ (u r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (unfolded_dissipation (hu.slice r ⟨hr.1.le,hr.2.trans ht.2⟩) hb hγ).2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hi.congr hh.symm),?_⟩
  rw [intervalIntegral.integral_of_le ht.1,integral_congr_ae hh,← intervalIntegral.integral_of_le ht.1]
  exact he

theorem unfolded_weak (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : t ∈ Icc (0:ℝ) T) (hd : ContDiff ℝ 2 ψ)
    (hB : Curvature ψ B) :
    Packets.WeakTest (fun r => velocityLaw (u r)) t (Packets.variation (unfolded b) γ ψ) ψ := by
  have he : Packets.variation (unfolded b) γ ψ = Packets.variation b γ ψ :=
    funext fun p => congrArg (fun r => speed p ^ γ * r) (unfolded_pair hb hd hB p)
  rw [he]
  exact weak_form hu hb hγ ht hd hB

end LongTime

end FengWangKac.Boltzmann
