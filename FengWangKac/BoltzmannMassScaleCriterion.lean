import FengWangKac.BoltzmannMassScaleHigh
import FengWangKac.BoltzmannMassScaleTruncation

/-! # The high density test on closed intervals and at either endpoint -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace MorreyTest
open LogPeak
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

def Window (u : ℝ → Velocity → ℝ) (s T A P : ℝ) :=
  ∃ Z : ℝ → ℝ, Measurable Z ∧ (∀ t, 0 < Z t) ∧
    (∀ᵐ t ∂volume.restrict (Ioc s T), High (u t) P (Z t)) ∧ LogCost s T A Z

theorem high_of_bounded (hM : 0 < M) (h : ∀ᵐ v, g v ≤ M) (P : ℝ) :
    High g P M := by
  intro L hL
  have hz : volume {v | L < g v} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h] with v hv
    exact (hv.trans hL).not_gt
  rw [Measure.real,hz,ENNReal.toReal_zero,mul_zero]
  positivity

theorem window_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 < s) (ht : s < T) (hp : 3/(3+γ) < P) :
    Window u s T (-γ-2) P ↔ Icc s T ⊆ smoothTimes u := by
  constructor
  · rintro ⟨Z,hm,hz,hu,h⟩
    exact high_regular hl hb hc hs ht hp hm hz hu h
  intro h
  obtain ⟨M,hM,hh⟩ := WeightedEndpoint.compact_bound isCompact_Icc h
  refine ⟨fun _ => M,measurable_const,fun _ => hM,?_,constant ht hM _⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hy
  exact high_of_bounded hM (hh t (Ioc_subset_Icc_self hy)) _

/-- One nondegenerate closed interval containing the time suffices.
In particular either endpoint may be used. -/
def Check (u : ℝ → Velocity → ℝ) (t A P : ℝ) :=
  ∃ s > (0:ℝ), ∃ T > s, t ∈ Icc s T ∧ Window u s T A P

theorem at_time (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < t) (hp : 3/(3+γ) < P) :
    Check u t (-γ-2) P ↔ LocallyBounded u t := by
  constructor
  · rintro ⟨s,hs,T,hT,ht',hw⟩
    exact (Superlevel.regular_def ht).mp ((window_iff hl hb hc hs hT hp).mp hw ht')
  rintro ⟨d,hd,M,hM,h⟩
  refine ⟨t,ht,t+d,lt_add_of_pos_right _ hd,⟨le_rfl,le_add_of_nonneg_right hd.le⟩,
    fun _ => M,measurable_const,fun _ => hM,?_,constant (lt_add_of_pos_right _ hd) hM _⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (μ := volume) (show ∀ᵐ z ∂volume, z ≠ t+d by rw [ae_iff]; simp)]
    with z hz hn
  apply high_of_bounded hM
  apply h
  rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
  linarith only [hz.2.lt_of_ne hn]

end MorreyTest
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
