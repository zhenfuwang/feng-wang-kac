import FengWangKac.BoltzmannSeedWeightPrice

/-! # Uniform propagation and dissipation on a fixed time window -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace WeightedSeed
open Relaxation Seed Fisher Fisher.PowerWeight
variable {b' : Angular} {j₀ k₀ i₀ : ℕ}

theorem propagate (h₀ : VerySoft γ₀) (hB : 0 < B) (hI : 0 < I)
    (ht₀ : 0 < t₀) (j : ℕ) (hM : 0 < M) :
    ∃ P > (0:ℝ), ∃ G > (0:ℝ), ∀ ⦃b : Angular⦄ ⦃l ν₀ γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      Bounds b B l ν₀ → γ ∈ Icc γ₀ (-2) → SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ t₀ → info j (u 0) ≤ I →
      (∀ t ∈ Icc 0 T, moment (2*(j+1)) (u t) ≤ M) →
      (∀ t ∈ Icc 0 T, info j (u t) ≤ P) ∧
      (∫ s in (0:ℝ)..T, 1+Retained.diss j b γ (u s)) ≤ G := by
  let K := upper j B γ₀ * (1+I)^3 * (1+M)^3
  have hk := upper_pos j hB γ₀
  have hK : 0 < K := by unfold K; positivity
  let P := (1+I)*exp ((K+1)*t₀)
  have hP : 0 < P := by unfold P; positivity
  refine ⟨P,hP,t₀+4*(I+2*K*(1+P)*t₀),by positivity,?_⟩
  intro b l ν₀ γ Λ T c C a A L u hb' hγ hg hd hu ht hi hm
  obtain ⟨_,_,_,_,hb,hν⟩ := hb'.power
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have hI' := (UniformCrossing.information_le hu.initial j).trans hi
  have hc (s) (hs : s ∈ Icc 0 T) :
      PowerWeight.charge j (PowerWeight.price j b γ) 3 (u s) ≤ K*(1+info j (u s)) := by
    have hp := PowerWeight.price_pos j b γ
    have hr := price_le j hb' h₀ hsoft hγ.1
    have hf := Weighted.information_nonnegative (u s)
    have hm' := Relaxation.moment_nonneg (hu.slice _ hs).density (2*(j+1))
    have hq := info_nonneg j (u s)
    have hy := hm s hs
    have hv := (Fisher.regular_antitone hu hb hsoft hg hd (left_mem_Icc.mpr hu.time)
      hs hs.1).trans hI'
    unfold PowerWeight.charge K
    gcongr
  have hu' (s) (hs : s ∈ Icc 0 T) : info j (u s) ≤ P := by
    have hw := PowerWeight.production j hsoft hb hν hg hd
    refine (le_add_of_nonneg_left zero_le_one).trans ((hw.exponential hu hb hsoft hc hs).trans ?_)
    have := info_nonneg j (u 0)
    unfold P
    gcongr
    exact hs.2.trans ht
  refine ⟨hu',?_⟩
  have hf (s) (hs : s ∈ Icc 0 T) :
      PowerWeight.charge j (2*PowerWeight.price j b γ) 3 (u s) ≤ 2*K*(1+P) := by
    have hx := hc s hs
    unfold PowerWeight.charge at *
    linarith only [hx,mul_le_mul_of_nonneg_left (hu' s hs) hK.le]
  have hy := Retained.integrated j hu hb hsoft hν hg hd hf (right_mem_Icc.mpr hu.time)
  have hv := Retained.diss_continuous j hu hb.folded hsoft
  rw [intervalIntegral.integral_add intervalIntegrable_const (hv.intervalIntegrable_of_Icc hu.time),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  linarith only [hy,hi,ht,info_nonneg j (u T),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*K*(1+P))]

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
