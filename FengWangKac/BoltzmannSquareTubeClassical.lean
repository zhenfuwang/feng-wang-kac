import FengWangKac.BoltzmannSquareTubeChange

/-! # Absolute collision variation on a logarithmically regular interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem variation (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hν : ν₀ < 1)
    (ht : t ∈ Icc 0 T) :
    Expected (full b γ).law (fun x => |Viscosity.difference (u t) x|)
      (fluxPrice b γ (u 0)) := by
  have hs := hu.slice _ ht
  have hc := Fisher.regular_cubic hu hb hγ hg hd ht
  have hi := Fisher.regular_antitone hu hb hγ hg hd (left_mem_Icc.mpr hu.time) ht ht.1
  have he (s : ℝ) :
      Expected ((spinLaw γ).prod volume) (fun z => |orbitChange s (u t) z|)
        (2 * Fisher.Temporal.cost γ (Fisher.cubicCap (u 0)) (Fisher.information (u 0)) * |s|) := by
    rw [two_mul]
    simp_rw [orbitChange_eq]
    exact Fisher.Temporal.variation hs hγ hc hi s
  have hh := orbit_expected (ClassicalUpgrade.firstMoment hb hν) γ hs.continuous.measurable
    (measurable_const (a := (1:ℝ))) (fun _ => zero_le_one)
    (K := 2 * Fisher.Temporal.cost γ (Fisher.cubicCap (u 0)) (Fisher.information (u 0)))
    (fun s _ => by simpa only [mul_one] using he s)
  simpa only [mul_one,fluxPrice] using hh

theorem classical_flux (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (hν : ν₀ < 1)
    (ht : t ∈ Icc 0 T) :
    Integrable (Viscosity.difference (u t)) (full b γ).law ∧
      (∫ v, ‖Q (full b γ) (u t) (u t) v‖) ≤ fluxPrice b γ (u 0) := by
  have h := variation hu hb hγ hg hd hν ht
  have hi := h.integrable.mono' (difference_meas
    (hu.slice _ ht).continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)
  refine ⟨hi,?_⟩
  rw [collision_eq]
  exact (nested_l1 hi).trans (by simpa only [Real.norm_eq_abs] using h.le)

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
