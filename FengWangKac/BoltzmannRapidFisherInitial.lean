import FengWangKac.BoltzmannRapidFisherTerminal
import FengWangKac.BoltzmannFisherCreationInitial

/-! # The diffusion rate under initial moment and floor hypotheses -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RapidFisher
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}
open UniformScore
variable {X₁ S₀ X₂ Y₀ : ℝ}

open Relaxation

/-- A single ordinary moment and the floor are imposed at the initial time.
Only the cubic integral has to be controlled on the stopped interval. -/
theorem initial_rate (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (j : ℕ) :
    ∃ n : ℕ, ∀ c₀ A₀ B : ℝ, 0 < c₀ → 0 < A₀ → 0 < B →
      ∀ N : ℝ, ∃ P > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ∈ Ioc (0:ℝ) 1 →
      (∀ v, bell c₀ A₀ v ≤ u 0 v) → moment (2*(n+6)) (u 0) ≤ N →
      (∀ r ∈ Icc 0 T, Expected volume (fun v => u r v^3) B) →
      T^(2/ν₀)*(1+PowerWeight.info j (u T)) ≤ P ∧ moment (2*(j+6)) (u T) ≤ P := by
  obtain ⟨i,_,_,hw⟩ := terminal j h₀ hb hν
  let n := max i j
  refine ⟨n,?_⟩
  intro c₀ A₀ B hc ha hB N
  obtain ⟨K,hK,hk⟩ := Uniform.from_cubic h₀ n B N
  let d := Spread.basePrice b B*(1+A₀)+1
  have hd : 0 < d := by
    have := Spread.basePrice_nonneg b hB.le
    unfold d
    positivity
  have hx : 0 < |N|+K := by positivity
  obtain ⟨P,hP,hp⟩ := hw _ A₀ (B+(|N|+K)) (Decay.amplitude_pos hc d 1) ha (by positivity)
  refine ⟨max P (|N|+K),hP.trans_le (le_max_left _ _),?_⟩
  intro γ Λ T c C a A L u hγ hg hs hu hT hl hn h₃
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have h₂ := (Uniform.moment_le hu.initial (by omega : 0 < 2*(n+6))
    (by omega : 2 ≤ 2*(n+6))).trans hn
  have hm (r) (hr : r ∈ Icc 0 T) {p : ℕ} (h : p ≤ 2*(n+6)) : moment p (u r) ≤ |N|+K :=
    (Uniform.moment_le (hu.slice _ hr) (by omega : 0 < 2*(n+6)) h).trans
      ((hk hb.folded hγ hu h₂ h₃ r hr).trans (add_le_add (hn.trans (le_abs_self _)) le_rfl))
  refine ⟨le_trans (hp hγ hg hs hu hT ?_
    (fun r hr => (hm r hr (by unfold n; omega)).trans (le_add_of_nonneg_left hB.le))
    (fun r hr => (h₃ r hr).trans (le_add_of_nonneg_right hx.le)))
    (le_max_left _ _),(hm T (right_mem_Icc.mpr hu.time) (by unfold n; omega)).trans
    (le_max_right _ _)⟩
  intro r hr v
  exact (mul_le_mul_of_nonneg_right (Decay.amplitude_mono hc.le hd.le (hr.2.trans hT.2))
    (exp_pos _).le).trans (Partial.compare_floor hu hb hsoft h₃ hc ha hl (lt_add_one _) hr v)

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
